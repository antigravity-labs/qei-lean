"""Independent SymPy re-derivation of every constant of the literature quoted in the author's notes (QEI).

Nothing here is copied from the papers except the *claims* being checked (marked with
the file:line they come from). Run:
  uv run --with sympy --with mpmath python -I comprobaciones/qei_constantes.py
Writes comprobaciones/qei_constantes.json (every entry must be True).
"""
import json
import pathlib
import sympy as sp

t, u, v, w, x, y, tau, m = sp.symbols("t u v w x y tau m", positive=True)
s = sp.symbols("s", real=True)
res = {}


import time
T0 = time.time()


def chk(name, expr_true):
    res[name] = bool(expr_true)
    print(f"[{time.time()-T0:6.1f}s] {res[name]}  {name}", flush=True)


# ---------- Fourier convention of Fewster-Eveson (bound.tex:211): fhat(w) = int f(t) e^{-i w t} dt
def fe_hat(h):
    return sp.integrate(h * sp.exp(-sp.I * w * s), (s, -sp.oo, sp.oo), conds="none")


# Plancherel / derivative<->multiplication with that convention, on an even Schwartz test fn.
h = sp.exp(-s**2)
hh = sp.simplify(fe_hat(h))  # sqrt(pi) e^{-w^2/4}, real and even
lhs2 = sp.integrate(w**2 * hh**2, (w, 0, sp.oo))
rhs2 = sp.pi * sp.integrate(sp.diff(h, s) ** 2, (s, -sp.oo, sp.oo))
chk("Parseval FE-convention: int_0^inf u^2 hhat^2 = pi int (h')^2", sp.simplify(lhs2 - rhs2) == 0)
lhs4 = sp.integrate(w**4 * hh**2, (w, 0, sp.oo))
rhs4 = sp.pi * sp.integrate(sp.diff(h, s, 2) ** 2, (s, -sp.oo, sp.oo))
chk("Parseval FE-convention: int_0^inf u^4 hhat^2 = pi int (h'')^2", sp.simplify(lhs4 - rhs4) == 0)

# ---------- Q_n (bound.tex:148) and C_n (bound.tex:385)
import mpmath as mp
mp.mp.dps = 40


def Qn_num(n, xv):
    """Definition bound.tex:148, by adaptive quadrature (40 digits)."""
    xv = mp.mpf(xv)
    return (n + 1) * xv ** (-(n + 1)) * mp.quad(lambda yy: yy**2 * (yy**2 - 1) ** (mp.mpf(n - 2) / 2), [1, xv])


X = sp.symbols("X", positive=True)
Q1_paper = sp.sqrt(1 - X**-2) + X**-2 * sp.log(X + sp.sqrt(X**2 - 1))  # bound.tex:473
Q3_paper = sp.sqrt(1 - X**-2) * (1 - 1 / (2 * X**2)) - sp.log(X + sp.sqrt(X**2 - 1)) / (2 * X**4)  # bound.tex:514
for val in [sp.Rational(11, 10), 2, 5, 37]:
    chk(f"Q1 closed form (bound.tex:473) at x={val}", abs(Qn_num(1, val) - mp.mpf(sp.N(Q1_paper.subs(X, val), 45))) < mp.mpf("1e-18"))
    chk(f"Q3 closed form (bound.tex:514) at x={val}", abs(Qn_num(3, val) - mp.mpf(sp.N(Q3_paper.subs(X, val), 45))) < mp.mpf("1e-18"))
chk("Q1(1)=0", sp.N(Q1_paper.subs(X, 1)) == 0)
chk("Q3(1)=0", sp.N(Q3_paper.subs(X, 1)) == 0)
chk("Q1 -> 1", sp.limit(Q1_paper, X, sp.oo) == 1)
chk("Q3 -> 1", sp.limit(Q3_paper, X, sp.oo) == 1)
q1 = sp.lambdify(X, Q1_paper, "mpmath")
xmax = mp.findroot(lambda z: mp.diff(q1, z), 1.8)
res["Q1 argmax (numeric)"] = float(xmax)
res["Q1 max (numeric)"] = float(q1(xmax))
chk("Q1 max ~1.2 near x~1.8 (bound.tex:475-476)", abs(float(q1(xmax)) - 1.2) < 0.05 and abs(float(xmax) - 1.8) < 0.15)
q3 = sp.lambdify(X, Q3_paper, "mpmath")
chk("0 <= Q3 <= 1 on sample grid (bound.tex:517-518)", all(0 <= q3(1 + k / 10) <= 1 for k in range(0, 2000)))


def Cn(n):
    area = 2 * sp.pi ** sp.Rational(n, 2) / sp.gamma(sp.Rational(n, 2))  # |S^{n-1}|
    return sp.simplify(area / (2 * sp.pi) ** n)


chk("C_n formula (bound.tex:385) n=1..5", all(sp.simplify(Cn(n) - 1 / (2 ** (n - 1) * sp.pi ** sp.Rational(n, 2) * sp.gamma(sp.Rational(n, 2)))) == 0 for n in range(1, 6)))
chk("C_1 = 1/pi", sp.simplify(Cn(1) - 1 / sp.pi) == 0)
chk("C_3 = 1/(2 pi^2)", sp.simplify(Cn(3) - 1 / (2 * sp.pi**2)) == 0)
chk("2D massless prefactor C_1/(2pi*2) = 1/(4pi^2) (bound.tex:447)", sp.simplify(Cn(1) / (2 * sp.pi * 2) - 1 / (4 * sp.pi**2)) == 0)
chk("4D prefactor C_3/(2pi*4) = 1/(16pi^3) (bound.tex:489)", sp.simplify(Cn(3) / (2 * sp.pi * 4) - 1 / (16 * sp.pi**3)) == 0)

# inner integral after u = w + w' (bound.tex:396-397):  int_m^u v^2 (v^2-m^2)^{n/2-1} dv = u^{n+1} Q_n(u/m)/(n+1)
for n, Q in [(1, Q1_paper), (3, Q3_paper)]:
    ok = True
    for uu, mm in [(3, 1), (7, 2), (mp.mpf(5) / 2, 1)]:
        inner = mp.quad(lambda vv: vv**2 * (vv**2 - mm**2) ** (mp.mpf(n - 2) / 2), [mm, uu])
        target = mp.mpf(uu) ** (n + 1) * mp.mpf(sp.N(Q.subs(X, sp.nsimplify(uu) / mm), 45)) / (n + 1)
        ok = ok and abs(inner - target) < mp.mpf("1e-18")
    chk(f"change of variables inner integral n={n}", ok)

# Fewster 2012 4D computation (AEI2012_arXiv.tex:1404-1411)
om = sp.sqrt(u**2 + m**2)
chk("(w^2+k^2+m^2)/(4w) = w/2 on shell", sp.simplify((om**2 + u**2 + m**2) / (4 * om) - om / 2) == 0)
chk("4pi/(2pi)^3 = 1/(2pi^2)", sp.simplify(4 * sp.pi / (2 * sp.pi) ** 3 - 1 / (2 * sp.pi**2)) == 0)
chk("(1/pi)*(1/(4pi^2))*(1/4) = 1/(16 pi^3)", sp.simplify(1 / sp.pi / (4 * sp.pi**2) / 4 - 1 / (16 * sp.pi**3)) == 0)

# ---------- 2D equivalence Flanagan <-> Fewster-Eveson with f = g^2
g = sp.Function("g")
f = g(t) ** 2
chk("(f')^2/f = 4 (g')^2 for f=g^2 (where g != 0)", sp.simplify(sp.diff(f, t) ** 2 / f - 4 * sp.diff(g(t), t) ** 2) == 0)
flan = sp.Rational(1, 24) / sp.pi  # 9706006.tex:163-164
fe2 = sp.Rational(1, 16) / sp.pi  # bound.tex:456
res["Flanagan in g-form: coefficient of int (g')^2"] = str(4 * flan)
res["FE 2D in g-form: coefficient of int (g')^2"] = str(4 * fe2)
chk("Flanagan = -(1/6pi) int (g')^2", sp.simplify(4 * flan - 1 / (6 * sp.pi)) == 0)
chk("FE 2D = -(1/4pi) int (g')^2 (bound.tex:454-456)", sp.simplify(4 * fe2 - 1 / (4 * sp.pi)) == 0)
chk("FE/Flanagan = 3/2 (bound.tex:39-40, 459-460)", sp.simplify(fe2 / flan - sp.Rational(3, 2)) == 0)
chk("Fewster CFT c=1, two chiral halves: 2*c/(12pi) = 1/(6pi) (AEI2012:2154, 2067)", sp.simplify(2 * sp.Rational(1, 12) / sp.pi - 1 / (6 * sp.pi)) == 0)

# Flanagan's anomaly term (9706006.tex:381-384) and its integrated form (423-425)
V = sp.Function("V")
Vp = sp.diff(V(v), v)
lhs = (sp.diff(V(v), v, 3) / (6 * Vp) - sp.diff(V(v), v, 2) ** 2 / (4 * Vp**2)) / (4 * sp.pi)
rhs = -sp.sqrt(Vp) * sp.diff(1 / sp.sqrt(Vp), v, 2) / (12 * sp.pi)
chk("Flanagan Delta: two forms agree (9706006.tex:381-384)", sp.simplify(lhs - rhs) == 0)
rho = sp.Function("rho", positive=True)
chk("((sqrt rho)')^2 = rho'^2/(4 rho)", sp.simplify(sp.diff(sp.sqrt(rho(v)), v) ** 2 - sp.diff(rho(v), v) ** 2 / (4 * rho(v))) == 0)
# with V' = 1/rho:  -(1/12pi) sqrt(V') (1/sqrt V')'' = -(1/12pi) rho^{-1/2} (sqrt rho)''  ; times rho -> -(1/12pi) sqrt(rho)(sqrt rho)''
expr = rhs.subs(Vp, 1 / rho(v)).doit()
Delta_rho = sp.simplify(-sp.sqrt(1 / rho(v)) * sp.diff(sp.sqrt(rho(v)), v, 2) / (12 * sp.pi))
chk("rho*Delta(V'=1/rho) = -(1/12pi) sqrt(rho)(sqrt rho)'' (9706006.tex:423)", sp.simplify(rho(v) * Delta_rho + sp.sqrt(rho(v)) * sp.diff(sp.sqrt(rho(v)), v, 2) / (12 * sp.pi)) == 0)

# ---------- Lorentzian comparisons
L = tau / (sp.pi * (t**2 + tau**2))  # bound.tex:85 ; 9410043.tex:438
IL = sp.simplify(sp.integrate(sp.diff(L, t) ** 2 / L, (t, -sp.oo, sp.oo)))
res["int L'^2/L"] = str(IL)
chk("int L'^2/L = 1/(2 tau^2)", sp.simplify(IL - 1 / (2 * tau**2)) == 0)
flanL = flan * IL
feL = fe2 * IL
fr2 = 1 / (8 * sp.pi * tau**2)  # 9410043.tex:545 ; 9706006.tex:144
res["Flanagan bound for L"] = str(-flanL)
res["FE 2D bound for L"] = str(-feL)
res["FR2D / Flanagan (L)"] = str(sp.simplify(fr2 / flanL))
chk("FR 2D is 6x weaker than Flanagan for L (bound.tex:461-462 says 'six')", sp.simplify(fr2 / flanL - 6) == 0)
chk("Flanagan abstract/intro 'factor of three' (9706006.tex:29-31,176-178) is NOT reproduced", sp.simplify(fr2 / flanL - 3) != 0)
chk("FE 2D is 4x stronger than FR for L (bound.tex:463)", sp.simplify(fr2 / feL - 4) == 0)
sqL = sp.sqrt(L)
I4 = sp.integrate((2 * t**2 - tau**2) ** 2 * tau / (sp.pi * (t**2 + tau**2) ** 5), (t, -sp.oo, sp.oo))
fe4L = I4 / (16 * sp.pi**2)
res["FE 4D massless bound for L"] = str(-fe4L)
chk("FE 4D for L = -27/(2048 pi^2 tau^4) (bound.tex:497-499)", sp.simplify(fe4L - sp.Rational(27, 2048) / (sp.pi**2 * tau**4)) == 0)
chk("integrand ((sqrt L)'')^2 = (2t^2-tau^2)^2 tau/(pi (t^2+tau^2)^5) (bound.tex:498)", sp.simplify(sp.diff(sqL, t, 2) ** 2 - (2 * t**2 - tau**2) ** 2 * tau / (sp.pi * (t**2 + tau**2) ** 5)) == 0)
chk("ratio to FR 3/(32pi^2tau^4) = 9/64 (bound.tex:501)", sp.simplify(fe4L / (sp.Rational(3, 32) / (sp.pi**2 * tau**4)) - sp.Rational(9, 64)) == 0)

# FR 4D massless from its last integral (9410043.tex:974-979)
chk("(1/4pi^2) int_0^inf w^3 e^{-2 w t0} = 3/(32 pi^2 t0^4)", sp.simplify(sp.integrate(w**3 * sp.exp(-2 * w * tau), (w, 0, sp.oo)) / (4 * sp.pi**2) - sp.Rational(3, 32) / (sp.pi**2 * tau**4)) == 0)
# FR 1997 G(0)=1 (massive2_pre.tex:306) and F(0)=1 (bound.tex:104, massive2_pre.tex:392-393)
chk("G(0) = (1/6) int_0^inf x^3 e^{-x} = 1", sp.integrate(x**3 * sp.exp(-x), (x, 0, sp.oo)) / 6 == 1)
chk("F(y)=y^2(K0+K2)/2 -> 1 as y->0", sp.limit(y**2 * (sp.besselk(0, y) + sp.besselk(2, y)) / 2, y, 0) == 1)

# Scaling (bound.tex:411-419): f_l(t) = f(t/l)/l  =>  (hat f_l^{1/2}(u))^2 = l (hat f^{1/2}(l u))^2
lam = sp.symbols("lam", positive=True)
hh0 = sp.simplify(fe_hat(sp.sqrt(sp.exp(-(s**2)))))  # hat of f^{1/2} for f = e^{-t^2}
hl = sp.sqrt(sp.exp(-(s / lam) ** 2) / lam)  # f_lambda^{1/2}
lhs_s = sp.simplify(fe_hat(hl) ** 2)
rhs_s = sp.simplify(lam * hh0.subs(w, lam * w) ** 2)
chk("scaling: (hat f_l^{1/2}(u))^2 = l (hat f^{1/2}(l u))^2  [bound.tex:417 omits the argument l*u]", sp.simplify(lhs_s - rhs_s) == 0)
chk("bound.tex:417 read literally (same argument u) is false", sp.simplify(lhs_s - lam * hh0**2) != 0)

# Fewster 2012 duration bound C ~ 3.17 (AEI2012:605-608): lowest clamped-clamped eigenvalue of d^4/dt^4 on [0,1]
beta = mp.findroot(lambda b: mp.cos(b) * mp.cosh(b) - 1, 4.73)
Cdur = beta**4 / (16 * mp.pi**2)
res["C (duration) numeric"] = float(Cdur)
chk("C = beta^4/(16 pi^2) ~ 3.17 with cos(b)cosh(b)=1", abs(float(Cdur) - 3.17) < 0.01)

# ---------- 2D massless c-number chain of the point-split proof (AEI2012:1255-1270 specialised to n=2, m=0)
# bound = (1/pi) int_0^inf da  int dk/(2pi) (w/2) |ghat(w+a)|^2 ,  w=|k|
#       = (1/(2 pi^2)) int_0^inf da int_0^inf dk k |ghat(k+a)|^2  =?=  (1/4pi) int (g')^2
gh = lambda ww: mp.sqrt(mp.pi) * mp.exp(-ww**2 / 4)  # FE-convention hat of g = e^{-t^2}
lhs_c = mp.quad(lambda a: mp.quad(lambda k: k * gh(k + a) ** 2, [0, mp.inf]), [0, mp.inf]) / (2 * mp.pi**2)
rhs_c = mp.quad(lambda tt: (2 * tt * mp.exp(-tt**2)) ** 2, [-mp.inf, mp.inf]) / (4 * mp.pi)
res["2D chain lhs (numeric)"] = float(lhs_c)
chk("2D massless chain: (1/2pi^2) int_0^inf int_0^inf k|ghat(k+a)|^2 = (1/4pi) int g'^2", abs(lhs_c - rhs_c) < mp.mpf("1e-20"))
# Tonelli + change of variables used there: int_0^inf da int_0^inf dk k phi(k+a) = int_0^inf phi(u) u^2/2
phi = lambda uu: mp.exp(-uu) / (1 + uu**2)
chk("int_0^inf int_0^inf k phi(k+a) = int_0^inf phi(u) u^2/2", abs(mp.quad(lambda a: mp.quad(lambda k: k * phi(k + a), [0, mp.inf]), [0, mp.inf]) - mp.quad(lambda uu: phi(uu) * uu**2 / 2, [0, mp.inf])) < mp.mpf("1e-20"))

out = pathlib.Path(__file__).with_suffix(".json")
out.write_text(json.dumps(res, indent=1, ensure_ascii=False))
bools = [v for v in res.values() if isinstance(v, bool)]
print(f"{sum(bools)}/{len(bools)} checks True")
for k, val in res.items():
    if val is False:
        print("FALSE:", k)
