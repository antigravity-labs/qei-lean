"""Independent re-derivation of the constants quoted in fuentes/ext-null/ESTRUCTURA-NULL.md
(line 17, extension E2: null QEI in 1+1 and DSNEC).

Convention of the Lean base (Mathlib): Fh(xi) = int e^{-2 pi i t xi} h(t) dt, xi in cycles.
Papers use e^{+-i k x}; for real windows |Fh| is even, so only 2 pi factors matter.

Nothing is copied from the papers except the *claims* being checked (marked file:line,
relative to fuentes/). Run (from the line-17 folder):
  .venv/bin/python -I comprobaciones/null_constantes.py
Writes comprobaciones/null_constantes.json; every entry must be True.
"""
import json
import pathlib
import time

import mpmath as mp
import numpy as np
import sympy as sp

mp.mp.dps = 30
T0 = time.time()
res = {}
vals = {}


def chk(name, ok, val=None):
    res[name] = bool(ok)
    if val is not None:
        vals[name] = str(val)
    print(f"[{time.time()-T0:6.1f}s] {res[name]}  {name}" + (f"   ({val})" if val is not None else ""), flush=True)


t, x, u, v, xi, k, lam0, L, al, dl = sp.symbols("t x u v xi k lambda0 L alpha delta", real=True)
lam0p, Lp, alp, dlp, s_ = sp.symbols("lambda0p Lp alphap deltap s", positive=True)

# ---------------------------------------------------------------- N1. chiral split of T00
# right-mover phi_R(t - x), left-mover phi_L(t + x); u = t - x, v = t + x,
# d_u = (d_t - d_x)/2, d_v = (d_t + d_x)/2 (2111.05772/DSNEC.tex:152, FH math-ph_0412028/main.tex:1524)
fR, fL = sp.Function("fR"), sp.Function("fL")
phi = fR(t - x) + fL(t + x)
T00 = (sp.diff(phi, t) ** 2 + sp.diff(phi, x) ** 2) / 2
du = lambda F: (sp.diff(F, t) - sp.diff(F, x)) / 2
dv = lambda F: (sp.diff(F, t) + sp.diff(F, x)) / 2
Tuu, Tvv = du(phi) ** 2, dv(phi) ** 2
chk("N1a T00 = T_uu + T_vv (FH main.tex:437: T^00 = T_R(u) + T_L(v))", sp.simplify(T00 - Tuu - Tvv) == 0)
chk("N1b T_uu depends only on the right-mover fR(t-x)", sp.simplify(Tuu - sp.diff(fR(t - x), t) ** 2) == 0)
chk("N1c T_vv depends only on the left-mover fL(t+x)", sp.simplify(Tvv - sp.diff(fL(t + x), t) ** 2) == 0)
# box mode with Bool=false (k = +omega) is exp(-i omega t + i omega x) = exp(-i omega (t-x)): right-mover
om = sp.symbols("omega", positive=True)
chk("N1d box mode k=+omega is a function of u=t-x only (right-mover -> T_uu = T_R)",
    sp.simplify(sp.exp(-sp.I * om * t + sp.I * om * x) - sp.exp(-sp.I * om * (t - x))) == 0)
# T(l,l) for l = alpha(1,-1) (FR95 left-moving geodesic) = 4 alpha^2 T_uu
TK = al**2 * (sp.diff(phi, t) - sp.diff(phi, x)) ** 2
chk("N1e T_{mu nu}K^mu K^nu, K=alpha(1,-1)  = 4 alpha^2 T_uu (only right-movers, FR95 9410043.tex:619-621)",
    sp.simplify(TK - 4 * al**2 * Tuu) == 0)

# ---------------------------------------------------------------- N2. chiral c-number, Mathlib convention
# gA = (1 + t/2) e^{-t^2/2} (real, not even, sign-changing: same test window as the base)
gA = (1 + t / 2) * sp.exp(-t**2 / 2)
FgA = sp.simplify(sp.integrate(gA * sp.exp(-2 * sp.pi * sp.I * t * xi), (t, -sp.oo, sp.oo)))
absF2 = sp.lambdify(xi, sp.simplify(sp.expand(FgA * sp.conjugate(FgA))), "mpmath")
Ig1 = sp.integrate(sp.diff(gA, t) ** 2, (t, -sp.oo, sp.oo))
# chiral c-number = half of vacC (one sign of momentum): cR(xi) = pi int_0^inf kappa |Fg(kappa+xi)|^2
two_int_cR = 2 * mp.quad(lambda X: mp.pi * mp.quad(lambda K: K * absF2(K + X), [0, 2, mp.inf]), [0, 2, mp.inf])
target = mp.mpf(sp.N(Ig1 / (8 * sp.pi), 30))
chk("N2 2 int_0^inf cR = (1/8pi) int gA'^2 (chiral FE-type constant, direct 2D quadrature)",
    abs(two_int_cR - target) < mp.mpf("1e-15"), f"{mp.nstr(two_int_cR, 15)} vs {mp.nstr(target, 15)}")

# ---------------------------------------------------------------- N3. FFK 2D bound (DSNEC.tex:346), m = 0
# Q(s) = (1/pi) int dk+ dk- /(2pi)^2 |gt|^2 (s k+ + k-)^2 Theta(s k+ + k-), s = e^{2 eta},
# gt(k) = int dt dx g e^{ikx} = (1/2) a^(k+) b^(k-) for g = a(x+) b(x-) (DSNEC.tex:148,156,341).
sa = 0.7  # width of a: a = e^{-x^2/(4 sa^2)}
ahat2 = lambda K: (2 * np.sqrt(np.pi) * sa) ** 2 * np.exp(-2 * sa**2 * K**2)  # |int a e^{iKx}|^2
# b = gA(x-) in variable x-; |b^(K)|^2 = |FgA(K/2pi)|^2 (|.| even for real b)
bhat2_np = sp.lambdify(xi, sp.simplify(sp.expand(FgA * sp.conjugate(FgA))), "numpy")
bhat2 = lambda K: np.real(bhat2_np(K / (2 * np.pi)))
a2norm = float(sp.integrate(sp.exp(-x**2 / (2 * sa**2)), (x, -sp.oo, sp.oo)))
Kp = np.linspace(-14, 14, 2801)
Km = np.linspace(-40, 40, 8001)
KP, KM = np.meshgrid(Kp, Km, indexing="ij")
W = ahat2(KP) * bhat2(KM) / 4.0


def Q(sv):
    z = sv * KP + KM
    integrand = W * np.where(z > 0, z**2, 0.0)
    return np.trapezoid(np.trapezoid(integrand, Km, axis=1), Kp) / (np.pi * 4 * np.pi**2)


Q0 = float(a2norm * Ig1 / (8 * sp.pi))
qs = {sv: Q(sv) for sv in [1e-8, 1e-3, 0.1, 0.5, 1.0, 3.0, 10.0]}
chk("N3a FFK 2D massless, eta -> -inf: Q -> (1/8pi) |a|^2 int b'^2 (= chiral FE-type)",
    abs(qs[1e-8] - Q0) / Q0 < 1e-6, f"{qs[1e-8]:.10f} vs {Q0:.10f}")
chk("N3b Q(e^{2eta}) >= Q(0+) for all sampled eta (inf is the single-null limit; Jensen)",
    all(q >= qs[1e-8] * (1 - 1e-9) for q in qs.values()), {k_: round(q_, 8) for k_, q_ in qs.items()})
# Jensen argument, symbolic: for even weight in K, (k+sK)_+^2 + (k-sK)_+^2 >= 2 k_+^2  (convexity)
# checked on a grid
kk, KK = np.meshgrid(np.linspace(-3, 3, 121), np.linspace(-3, 3, 121))
pos = lambda z: np.maximum(z, 0.0) ** 2
chk("N3c convexity: (k+K)_+^2 + (k-K)_+^2 >= 2 (k)_+^2 on a grid", bool(np.all(pos(kk + KK) + pos(kk - KK) >= 2 * pos(kk) - 1e-12)))

# ---------------------------------------------------------------- N4. Lorentzian windows, null
Lor = lam0p / (sp.pi * (t**2 + lam0p**2))
I_sqrtL = sp.simplify(sp.integrate(sp.diff(sp.sqrt(Lor), t) ** 2, (t, -sp.oo, sp.oo)))
chk("N4a int ((sqrt L)')^2 = 1/(8 lambda0^2)", sp.simplify(I_sqrtL - 1 / (8 * lam0p**2)) == 0, I_sqrtL)
FH = -I_sqrtL / (12 * sp.pi)      # FH main.tex:1217, c = 1, sharp
FEc = -I_sqrtL / (8 * sp.pi)      # chiral FE-type (N2)
FR = -1 / (16 * sp.pi * lam0p**2)  # FR95 9410043.tex:653-655 (null), quoted again PRDqnei.tex:235-237
chk("N4b FH (sharp) null Lorentzian = -1/(96 pi lambda0^2)", sp.simplify(FH + 1 / (96 * sp.pi * lam0p**2)) == 0)
chk("N4c chiral FE-type null Lorentzian = -1/(64 pi lambda0^2)", sp.simplify(FEc + 1 / (64 * sp.pi * lam0p**2)) == 0)
chk("N4d FR95 / FH = 6 and FR95 / FE-type = 4 (same ratios as the timelike case, DISENO E7)",
    sp.simplify(FR / FH) == 6 and sp.simplify(FR / FEc) == 4)
chk("N4e FE-type / FH = 3/2 (chiral, same as FE/Flanagan)", sp.simplify(FEc / FH) == sp.Rational(3, 2))
# FR95 box null bound 9410043.tex:628-630 -> L -> oo gives :653-655
boxFR = -2 * sp.pi * alp**2 / Lp**2 / (sp.cosh(8 * sp.pi * alp * lam0p / Lp) - 1)
chk("N4f FR95 box null bound (9410043.tex:628-630) -> -1/(16 pi lambda0^2) as L -> oo (independent of alpha)",
    sp.simplify(sp.limit(boxFR, Lp, sp.oo) + 1 / (16 * sp.pi * lam0p**2)) == 0)
# affine rescaling invariance of the chiral bound: T(K,K)(lambda) = 4 alpha^2 T_uu(2 alpha lambda) along x=-t
# int F(lam) 4a^2 T(2 a lam) dlam = int G(w) T(w) dw with G(w) = 2a F(w/2a);  int ((sqrt G)')^2 = int ((sqrt F)')^2
F_ = sp.exp(-t**2)  # any positive window
G_ = 2 * alp * F_.subs(t, u / (2 * alp))
chk("N4g null chiral bound is affine-rescaling invariant: int((sqrt G)')^2 dw = int((sqrt F)')^2 dlam",
    sp.simplify(sp.integrate(sp.diff(sp.sqrt(G_), u) ** 2, (u, -sp.oo, sp.oo))
                - sp.integrate(sp.diff(sp.sqrt(F_), t) ** 2, (t, -sp.oo, sp.oo))) == 0)

# ---------------------------------------------------------------- N5. SNEC 2D coefficient (2108.06068)
# main.tex:160-178: smear f(x/delta)^2/delta with int f^2 = 1, bound -(1/(12 pi delta^2)) int f'(s)^2 ds
f_ = (2 * sp.pi) ** sp.Rational(-1, 4) * sp.exp(-t**2 / 4)
Gs = f_.subs(t, u / dlp) ** 2 / dlp
lhsFH = sp.integrate(sp.diff(sp.sqrt(Gs), u) ** 2, (u, -sp.oo, sp.oo)) / (12 * sp.pi)
rhsFF = sp.integrate(sp.diff(f_, t) ** 2, (t, -sp.oo, sp.oo)) / (12 * sp.pi * dlp**2)
chk("N5 Fliss-Freivogel 2D SNEC coefficient 1/(12 pi delta^2) = FH with c = 1 (main.tex:178)",
    sp.simplify(lhsFH - rhsFF) == 0)

# ---------------------------------------------------------------- N6. FFK constants
n = sp.symbols("n", positive=True)
cT = lambda nn: 1 / ((4 * sp.pi) ** sp.Rational(nn - 1, 2) * sp.gamma(sp.Rational(nn + 1, 2)))  # DSNEC.tex:387
chk("N6a c^(2) = 1/pi (matches the 2D boxed e^{2eta}/pi, DSNEC.tex:346)", sp.simplify(cT(2) - 1 / sp.pi) == 0)
chk("N6b c^(4) = 1/(6 pi^2); half of it = 1/(12 pi^2) as in DSNEC.tex:759", sp.simplify(cT(4) - 1 / (6 * sp.pi**2)) == 0)
Pn = lambda nn: sp.Rational(nn - 2, nn + 2) * (sp.sqrt(sp.Rational(nn - 2, nn + 2)) + sp.sqrt(sp.Rational(nn + 2, nn - 2))) ** nn
chk("N6c c^(4) P_4(beta0)/8 = 16/(81 pi^2) (DSNEC.tex:872)", sp.simplify(cT(4) * Pn(4) / 8 - sp.Rational(16, 81) / sp.pi**2) == 0)
A4 = sp.simplify(1 / (2 * (8 * sp.pi) ** 2) * Pn(4))
chk("N6d A_4 = 2/(27 pi^2) = 7.505e-3 (DSNEC.tex:846, quoted 7.51e-3 at :852)",
    sp.simplify(A4 - sp.Rational(2, 27) / sp.pi**2) == 0 and abs(float(A4) - 7.51e-3) < 5e-6, float(A4))
# boost-optimised 4D bound for square-root Gaussians, from DSNEC.tex:759 WITHOUT dropping <1> = 1/2
beta = sp.symbols("beta", positive=True)
mom = {0: sp.Rational(1, 2), 2: sp.Rational(1, 8), 4: sp.Rational(3, 32)}  # DSNEC.tex:838 with delta=1
Qexact = (beta**3 * mom[4] * mom[0] + 6 * beta * mom[2] ** 2 + mom[0] * mom[4] / beta) / (12 * sp.pi**2)
b0 = [r for r in sp.solve(sp.diff(Qexact, beta), beta) if r.is_positive][0]
Qex0 = sp.nsimplify(sp.simplify(Qexact.subs(beta, b0)))
chk("N6e 4D boost-optimised bound, sqrt-Gaussians, from :759 with <1>=1/2: 1/(48 sqrt3 pi^2) = 1.2187e-3",
    sp.simplify(Qex0 - 1 / (48 * sp.sqrt(3) * sp.pi**2)) == 0, sp.N(Qex0, 6))
Q778 = (beta**3 * mom[4] + 6 * beta * mom[2] ** 2 + mom[4] / beta) / (12 * sp.pi**2)  # DSNEC.tex:778 literally
b1 = [r for r in sp.solve(sp.diff(Q778, beta), beta) if r.is_positive][0]
q778 = sp.N(Q778.subs(beta, b1), 6)
chk("N6f eq. :778 taken literally with the moments of :838 gives 1.949e-3, not the 2.18e-3 of :851 (discrepancy)",
    abs(float(q778) - 2.18e-3) > 1e-4 and abs(float(q778) - 1.949e-3) < 1e-6, q778)
# direct numerical check of N6e from the boxed formula :382 (n=4, m=0), no moments:
Kq = np.linspace(-9, 9, 1801)
A_, B_ = np.meshgrid(Kq, Kq, indexing="ij")
gt2 = 0.25 * (2 * np.sqrt(np.pi)) ** 2 * np.exp(-2 * A_**2) * (2 * np.sqrt(np.pi)) ** 2 * np.exp(-2 * B_**2) / (2 * np.pi)
# a = b = (2pi)^(-1/4) e^{-x^2/4}  ->  |a^|^2 = (2pi)^(-1/2) 4pi e^{-2K^2}; gt = (1/2) a^ b^


def Q4(eta):
    ke = np.exp(eta) * A_ + np.exp(-eta) * B_
    integ = gt2 * np.where(ke > 0, ke**4, 0.0) * np.exp(2 * eta)
    return float(cT(4)) * np.trapezoid(np.trapezoid(integ, Kq, axis=1), Kq) / (4 * np.pi**2)


q4 = min(Q4(e) for e in np.linspace(-1.2, 0.6, 181))
chk("N6g numerical min over eta of :382 (n=4,m=0) for sqrt-Gaussians = 1.2187e-3 (confirms N6e)",
    abs(q4 - float(Qex0)) < 2e-6, f"{q4:.7f}")

# ---------------------------------------------------------------- N7. non-product smearing in 2D
# int int G(u,v)^2 T_R(u) du dv = int h(u)^2 T_R(u) du, h = sqrt(int G^2 dv) (FH main.tex:1603-1608);
# Minkowski/Cauchy-Schwarz: int h'^2 <= int int (d_u G)^2 (so a G-only bound follows).
Gnp = lambda U, V: np.exp(-(U**2 + V**2 + U * V) / 2) * (1 + 0.3 * U * V)
U1 = np.linspace(-9, 9, 3601)
V1 = np.linspace(-9, 9, 3601)
UU, VV = np.meshgrid(U1, V1, indexing="ij")
G2 = Gnp(UU, VV) ** 2
h = np.sqrt(np.trapezoid(G2, V1, axis=1))
hp = np.gradient(h, U1)
dG = np.gradient(Gnp(UU, VV), U1, axis=0)
lhs7 = np.trapezoid(hp**2, U1)
rhs7 = np.trapezoid(np.trapezoid(dG**2, V1, axis=1), U1)
chk("N7 int h'^2 <= int int (d_u G)^2 for a non-product G", lhs7 <= rhs7 * (1 + 1e-9), f"{lhs7:.6f} <= {rhs7:.6f}")

# ---------------------------------------------------------------- N8. box, right-movers only
# c-number of right-movers = boxC/2 = sum_{m<N} pi(m+1)/L^2 |Fg((m+1)/L + xi)|^2 ; bound (chiral)
# -(1/8pi) int g'^2 - (pi/L) int_0^inf u |Fg|^2   (= half of box_cnumber_le, QEI_Fourier.lean:423)
Lb, Nb = 10, 40
cbox = lambda X: sum(mp.pi * (m + 1) / Lb**2 * absF2(mp.mpf(m + 1) / Lb + X) for m in range(Nb))
two_int_cbox = 2 * mp.quad(cbox, [0, 0.5, 1, 2, 4, mp.inf])
corr = mp.pi / Lb * mp.quad(lambda U: U * absF2(U), [0, 1, mp.inf])
bound8 = target + corr
chk("N8 box right-movers (L=10,N=40, gA): 2 int c_R,box <= (1/8pi) int g'^2 + (pi/L) int u|Fg|^2",
    two_int_cbox <= bound8, f"{mp.nstr(two_int_cbox, 10)} <= {mp.nstr(bound8, 10)}")

out = pathlib.Path(__file__).with_suffix(".json")
out.write_text(json.dumps({"results": res, "values": vals, "all_true": all(res.values())}, indent=1, ensure_ascii=False))
print(f"\n{sum(res.values())}/{len(res)} True  -> {out.name}")
