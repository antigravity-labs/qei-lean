"""Ledger checks for the line-17 article (articulo/LEDGER.md, section "Convenciones y traducciones").

Purpose: verify, independently of the Lean proofs and of qei_checks.py, that every Lean bound
(written in Mathlib's Fourier convention) is the SAME number as the bound in the form used by the
literature, so that the article can quote both forms without a hidden factor 2, 2pi or 1/2.

    Mathlib:   F h (xi)  = int h(t) exp(-2 pi i t xi) dt        (cycles)
    FE98:      hat h (w) = int h(t) exp(-i w t) dt               (bound.tex:208-211, radians)
    so         hat h (w) = F h (w / 2pi).

Routes are deliberately different from qei_checks.py: the papers' forms are computed from the
FE98 transform directly; the Lean c-numbers vacC, vacC3 are integrated as DOUBLE integrals
(kappa, xi) with mpmath, without the Tonelli formula that the Lean proof uses.

Run (from the line-17 folder; the Mac may be loaded):
  nice -n 10 .venv/bin/python -I articulo/ledger_checks.py
Writes articulo/ledger_checks.json; every entry of "checks" must be True.
"""
import json
import pathlib
import time

import mpmath as mp
import sympy as sp

mp.mp.dps = 20
T0 = time.time()
checks, values = {}, {}


def chk(name, ok, val=None):
    checks[name] = bool(ok)
    if val is not None:
        values[name] = val
    print(f"[{time.time()-T0:6.1f}s] {bool(ok)}  {name}" + (f"   ({val})" if val is not None else ""), flush=True)


t, xi, w, u, v = sp.symbols("t xi omega u v", real=True)
sig, L, tau, c = sp.symbols("sigma L tau c", positive=True)
pi, I, oo = sp.pi, sp.I, sp.oo


def F_mathlib(h, var=xi):
    return sp.simplify(sp.integrate(h * sp.exp(-2 * pi * I * t * var), (t, -oo, oo), conds="none"))


def F_fe(h, var=w):
    return sp.simplify(sp.integrate(h * sp.exp(-I * var * t), (t, -oo, oo), conds="none"))


def I_R(expr, var=t):
    return sp.simplify(sp.integrate(expr, (var, -oo, oo), conds="none"))


def abs2(z):
    return sp.simplify(sp.expand(z * sp.conjugate(z)))


# windows: gA real, NOT even, changes sign at t = -2; gG: g^2 = normal density of width sigma
gA = (1 + t / 2) * sp.exp(-t**2 / 2)
gG = (2 * pi * sig**2) ** sp.Rational(-1, 4) * sp.exp(-t**2 / (4 * sig**2))

# ---------------------------------------------------------------- 0. the convention itself
chk("C0 Mathlib convention: F[exp(-pi t^2)](xi) = exp(-pi xi^2)",
    sp.simplify(F_mathlib(sp.exp(-pi * t**2)) - sp.exp(-pi * xi**2)) == 0)
FgA = F_mathlib(gA)
FgA_fe = F_fe(gA)
chk("C1 FE98 transform = Mathlib transform at w/2pi (gA): hat g(w) = F g(w/2pi)",
    sp.simplify(FgA_fe - FgA.subs(xi, w / (2 * pi))) == 0)
phiA = abs2(FgA)          # |F gA|^2, even in xi (gA real)
chk("C2 |F g|^2 is even for real g (gA; Lean fourier_neg_of_real)", sp.simplify(phiA - phiA.subs(xi, -xi)) == 0)

# ---------------------------------------------------------------- 1. integrals of the window
dA2 = I_R(sp.diff(gA, t) ** 2)
ddA2 = I_R(sp.diff(gA, t, 2) ** 2)
gA2 = I_R(gA**2)
chk("W1 int gA'^2 = 11 sqrt(pi)/16, int gA''^2 = 39 sqrt(pi)/32, int gA^2 = 9 sqrt(pi)/8",
    sp.simplify(dA2 - 11 * sp.sqrt(pi) / 16) == 0 and sp.simplify(ddA2 - 39 * sp.sqrt(pi) / 32) == 0
    and sp.simplify(gA2 - 9 * sp.sqrt(pi) / 8) == 0,
    [str(dA2), str(ddA2), str(gA2)])
chk("W2 Plancherel with derivatives, Mathlib (Lean integral_norm_sq_deriv/_deriv2): "
    "int g'^2 = int (2 pi xi)^2 |Fg|^2, int g''^2 = int (2 pi xi)^4 |Fg|^2 (gA)",
    sp.simplify(I_R((2 * pi * xi) ** 2 * phiA, xi) - dA2) == 0
    and sp.simplify(I_R((2 * pi * xi) ** 4 * phiA, xi) - ddA2) == 0)

CA = sp.simplify(sp.integrate(xi * phiA, (xi, 0, oo), conds="none"))
chk("W3 C(gA) = int_0^inf u |F gA(u)|^2 du = 5/(16 pi) exactly, so the box correction (2pi/L) C(gA) is 1/16 at L = 10",
    sp.simplify(CA - 5 / (16 * pi)) == 0 and sp.simplify(2 * pi / 10 * CA - sp.Rational(1, 16)) == 0, str(CA))

# ---------------------------------------------------------------- 2. 1+1 and 3+1: Lean form = FE98 form
# FE98 2D massless, bound.tex:447-456 (f^{1/2} = g):  (1/4pi^2) int_0^inf u^2 |hat g(u)|^2 du = (1/4pi) int g'^2
phiA_fe = abs2(FgA_fe)
fe2_lit = sp.simplify(sp.integrate(w**2 * phiA_fe, (w, 0, oo), conds="none") / (4 * pi**2))
fe4_lit = sp.simplify(sp.integrate(w**4 * phiA_fe, (w, 0, oo), conds="none") / (16 * pi**3))
chk("T1 1+1: FE98 literal (1/4pi^2) int_0^inf u^2 |hat g|^2 = (1/4pi) int g'^2 (gA)",
    sp.simplify(fe2_lit - dA2 / (4 * pi)) == 0, str(fe2_lit))
chk("T2 3+1: FE98 literal (1/16pi^3) int_0^inf u^4 |hat g|^2 = (1/16pi^2) int g''^2 (gA)",
    sp.simplify(fe4_lit - ddA2 / (16 * pi**2)) == 0, str(fe4_lit))
chk("T3 Lean constants in Mathlib frequencies: (1/4pi) int g'^2 = pi int xi^2|Fg|^2 = 2pi int_0^inf xi^2|Fg|^2; "
    "(1/16pi^2) int g''^2 = pi^2 int xi^4 |Fg|^2 (gA)",
    sp.simplify(pi * I_R(xi**2 * phiA, xi) - dA2 / (4 * pi)) == 0
    and sp.simplify(2 * pi * sp.integrate(xi**2 * phiA, (xi, 0, oo), conds="none") - dA2 / (4 * pi)) == 0
    and sp.simplify(pi**2 * I_R(xi**4 * phiA, xi) - ddA2 / (16 * pi**2)) == 0)

# Lean's c-numbers as DOUBLE integrals (no Tonelli formula): vacC = 2pi int_0^inf k |Fg(k+xi)|^2 dk
phiA_n = sp.lambdify(xi, phiA, "mpmath")
vac2 = 2 * mp.quad(lambda x: 2 * mp.pi * mp.quad(lambda k: k * phiA_n(k + x), [0, 1, mp.inf]), [0, 1, mp.inf])
vac4 = 2 * mp.quad(lambda x: 4 * mp.pi**2 * mp.quad(lambda k: k**3 * phiA_n(k + x), [0, 1, mp.inf]), [0, 1, mp.inf])
fe2_n = mp.mpf(sp.N(dA2 / (4 * pi), 25))
fe4_n = mp.mpf(sp.N(ddA2 / (16 * pi**2), 25))
chk("T4 Lean two_integral_vacC: 2 int_0^inf vacC (double quadrature) = (1/4pi) int g'^2 (gA)",
    abs(vac2 / fe2_n - 1) < 1e-12, f"{mp.nstr(vac2, 15)} vs {mp.nstr(fe2_n, 15)}")
chk("T5 Lean two_integral_vacC3: 2 int_0^inf vacC3 (double quadrature) = (1/16pi^2) int g''^2 (gA)",
    abs(vac4 / fe4_n - 1) < 1e-12, f"{mp.nstr(vac4, 15)} vs {mp.nstr(fe4_n, 15)}")
chk("T6 null c-number vacC/2 gives (1/8pi) int g'^2 = (pi/2) int xi^2|Fg|^2 (Lean fe_chiral_const_fourier, "
    "qei_null_1p1_of_interface); FH (1/12pi) int g'^2 = (pi/3) int xi^2|Fg|^2 (Lean fh_const_fourier) (gA)",
    abs(vac2 / 2 / (fe2_n / 2) - 1) < 1e-12
    and sp.simplify(pi / 2 * I_R(xi**2 * phiA, xi) - dA2 / (8 * pi)) == 0
    and sp.simplify(pi / 3 * I_R(xi**2 * phiA, xi) - dA2 / (12 * pi)) == 0)

# ---------------------------------------------------------------- 3. f = g^2 forms (Flanagan, FE98, FH)
phiA_fe_n = sp.lambdify(w, phiA_fe, "mpmath")
Lt, Nt = 10, 3
corr_m = 2 * mp.pi / Lt * mp.quad(lambda q: q * phiA_n(q), [0, 1, mp.inf])
corr_fe = 1 / (2 * mp.pi * Lt) * mp.quad(lambda q: q * phiA_fe_n(q), [0, 1, mp.inf])
tail_m = 2 * mp.pi * mp.quad(lambda q: q**2 * phiA_n(q), [mp.mpf(Nt + 1) / Lt, 1, mp.inf])
tail_fe = 1 / (4 * mp.pi**2) * mp.quad(lambda q: q**2 * phiA_fe_n(q), [2 * mp.pi * (Nt + 1) / Lt, 7, mp.inf])
chk("T7 box terms in the FE98 convention (gA, L = 10, N = 3): (2pi/L) int_0^inf u|Fg(u)|^2 du = "
    "(1/(2 pi L)) int_0^inf w |hat g(w)|^2 dw, and the cut-off tail of box_cnumber_ge "
    "2pi int_{(N+1)/L}^inf u^2|Fg|^2 = (1/4pi^2) int_{2pi(N+1)/L}^inf w^2 |hat g|^2",
    abs(corr_m / corr_fe - 1) < 1e-12 and abs(tail_m / tail_fe - 1) < 1e-12,
    f"{mp.nstr(corr_m, 12)} ; tail {mp.nstr(tail_m, 12)}")

g = sp.Function("g")
f = g(t) ** 2
chk("F1 pointwise (f')^2/f = 4 g'^2 for f = g^2 where g != 0 (generic g; Lean flanagan_integrand)",
    sp.simplify(sp.diff(f, t) ** 2 / f - 4 * sp.diff(g(t), t) ** 2) == 0)
chk("F2 the same identity integrated for gA (zero at t = -2, where both integrands are 0): "
    "int (f')^2/f = 4 int gA'^2",
    sp.simplify(I_R(sp.simplify(sp.diff(gA**2, t) ** 2 / gA**2)) - 4 * dA2) == 0)
chk("F3 Flanagan -(1/24pi) int f'^2/f = -(1/6pi) int g'^2; FE98 -(1/16pi) int f'^2/f = -(1/4pi) int g'^2; "
    "Flanagan/FE = 2/3; FH static c_L = c_R = 1: 2/(12pi) = 1/(6pi) = Flanagan; chiral FE-type/FH = 3/2",
    sp.Rational(1, 24) * 4 == sp.Rational(1, 6) and sp.Rational(1, 16) * 4 == sp.Rational(1, 4)
    and sp.simplify((1 / (6 * pi)) / (1 / (4 * pi))) == sp.Rational(2, 3)
    and sp.simplify(2 / (12 * pi) - 1 / (6 * pi)) == 0
    and sp.simplify((1 / (8 * pi)) / (1 / (12 * pi))) == sp.Rational(3, 2))

# ---------------------------------------------------------------- 4. Gaussian and Lorentzian closed forms
FgG = F_mathlib(gG)
phiG = abs2(FgG)
dG2 = I_R(sp.diff(gG, t) ** 2)
ddG2 = I_R(sp.diff(gG, t, 2) ** 2)
corrG = sp.simplify(2 * pi / L * sp.integrate(xi * phiG, (xi, 0, oo), conds="none"))
gauss = {
    "int g'^2": dG2, "int g''^2": ddG2,
    "FE 1+1": -dG2 / (4 * pi), "Flanagan": -dG2 / (6 * pi), "FH chiral, c": -c * dG2 / (12 * pi),
    "null FE-type": -dG2 / (8 * pi), "FE 3+1": -ddG2 / (16 * pi**2), "box correction": corrG,
}
gauss = {k: sp.simplify(val) for k, val in gauss.items()}
chk("G1 Gaussian (g^2 = normal density, width sigma): int g'^2 = 1/(4 sigma^2), FE -1/(16 pi sigma^2), "
    "Flanagan -1/(24 pi sigma^2), FH chiral -c/(48 pi sigma^2), null FE-type -1/(32 pi sigma^2), "
    "FE 3+1 -3/(256 pi^2 sigma^4), box correction (2pi/L) int_0^inf u|Fg|^2 = 1/(sqrt(8 pi) sigma L)",
    sp.simplify(gauss["int g'^2"] - 1 / (4 * sig**2)) == 0
    and sp.simplify(gauss["FE 1+1"] + 1 / (16 * pi * sig**2)) == 0
    and sp.simplify(gauss["Flanagan"] + 1 / (24 * pi * sig**2)) == 0
    and sp.simplify(gauss["FH chiral, c"] + c / (48 * pi * sig**2)) == 0
    and sp.simplify(gauss["null FE-type"] + 1 / (32 * pi * sig**2)) == 0
    and sp.simplify(gauss["FE 3+1"] + 3 / (256 * pi**2 * sig**4)) == 0
    and sp.simplify(gauss["box correction"] - 1 / (sp.sqrt(8 * pi) * sig * L)) == 0,
    {k: sp.latex(val) for k, val in gauss.items()})
fL = tau / (pi * (t**2 + tau**2))
J = sp.simplify(sp.integrate(sp.simplify(sp.diff(fL, t) ** 2 / fL), (t, -oo, oo)))
lor = {"FE 1+1": -J / (16 * pi), "Flanagan": -J / (24 * pi), "FR95": -1 / (8 * pi * tau**2)}
lor = {k: sp.simplify(val) for k, val in lor.items()}
chk("G2 Lorentzian f = tau/(pi(t^2+tau^2)) (sqrt f is not Schwartz: constants only, outside the Lean theorems): "
    "int f'^2/f = 1/(2 tau^2); FE -1/(32 pi tau^2), Flanagan -1/(48 pi tau^2), FR95 (9410043.tex:539-546) "
    "-1/(8 pi tau^2); FR95/FE = 4, FR95/Flanagan = 6",
    sp.simplify(J - 1 / (2 * tau**2)) == 0 and sp.simplify(lor["FE 1+1"] + 1 / (32 * pi * tau**2)) == 0
    and sp.simplify(lor["Flanagan"] + 1 / (48 * pi * tau**2)) == 0
    and sp.simplify(lor["FR95"] / lor["FE 1+1"]) == 4 and sp.simplify(lor["FR95"] / lor["Flanagan"]) == 6,
    {k: sp.latex(val) for k, val in lor.items()})

# ---------------------------------------------------------------- 5. box: normalisation, weights, floor bound
n_ = sp.symbols("n", positive=True, integer=True)
om = 2 * pi * n_ / L
pt = (-I * om) / sp.sqrt(2) / sp.sqrt(2 * L * om)       # boxP false (X_t = d_t phi / sqrt 2)
px = (I * om) / sp.sqrt(2) / sp.sqrt(2 * L * om)        # boxP true for k = +omega
chk("B1 boxP weight: |p_t|^2 + |p_x|^2 = omega/(2L) = pi|n|/L^2 (Lean box_weight); "
    "null weight |(p_t - p_x)/sqrt2|^2 = pi|n|/L^2 for right movers, 0 for left movers (Lean null_weight)",
    sp.simplify(abs2(pt) + abs2(px) - pi * n_ / L**2) == 0
    and sp.simplify(abs2((pt - px) / sp.sqrt(2)) - pi * n_ / L**2) == 0
    and sp.simplify(abs2((pt - (-px)) / sp.sqrt(2))) == 0)
# classical energy of phi = sum_n (u_n alpha_n + cc), u_n = (2L w)^{-1/2} e^{-i w t + i k x}, n = 1, -1, 2
x = sp.symbols("x", real=True)
al = sp.symbols("a1 a2 a3", complex=True)
ns = [1, -1, 2]
phi = 0
for a_, nn in zip(al, ns):
    ww = 2 * pi * abs(nn) / L
    kk = 2 * pi * nn / L
    um = sp.exp(-I * ww * t + I * kk * x) / sp.sqrt(2 * L * ww)
    phi += um * a_ + sp.conjugate(um) * sp.conjugate(a_)
T00 = (sp.diff(phi, t) ** 2 + sp.diff(phi, x) ** 2) / 2
H = sp.simplify(sp.integrate(sp.expand(T00), (x, 0, L)))
Hexp = sum(2 * pi * abs(nn) / L * a_ * sp.conjugate(a_) for a_, nn in zip(al, ns))
chk("B2 normalisation: int_0^L (1/2)(phi_t^2 + phi_x^2) dx = sum_n omega_n |alpha_n|^2 (modes n = 1, -1, 2): "
    "T00 = :X_t^2: + :X_x^2: with X = d phi/sqrt2 is the canonical energy density, hbar = c = 1",
    sp.simplify(sp.expand(H - Hexp)) == 0)
xx = sp.symbols("x", positive=True)
fl = sp.floor(xx)
chk("B3 floor bound behind box_cnumber_le: floor(x)(floor(x)+1) <= x^2 + x and > x^2 - x for x > 0 "
    "(gives 2 int boxC <= 2pi int_0^inf u^2 phi + (2pi/L) int_0^inf u phi, and 2pi int_0^inf u^2 phi = (1/4pi) int g'^2)",
    all((sp.floor(q) * (sp.floor(q) + 1) <= q**2 + q) and (sp.floor(q) * (sp.floor(q) + 1) > q**2 - q)
        for q in [sp.Rational(k, 7) for k in range(1, 200)]))
# 2 int_0^inf boxC (N = infinity) = sum_m 4 pi (m+1)/L^2 int_{(m+1)/L}^inf phi, for gA, L = 10
Lv = 10
phiA_mp = phiA_n
tails = []
s_box = mp.mpf(0)
for m in range(0, 80):
    a = mp.mpf(m + 1) / Lv
    term = 4 * mp.pi * (m + 1) / Lv**2 * mp.quad(phiA_mp, [a, a + 1, mp.inf])
    s_box += term
    if term < mp.mpf(10) ** -25:
        break
corrA = 2 * mp.pi / Lv * mp.quad(lambda q: q * phiA_mp(q), [0, 1, mp.inf])
casA = mp.pi / (6 * Lv**2) * mp.mpf(sp.N(gA2, 25))
chk("B4 gA, L = 10: FE - corr <= 2 int boxC(N = inf) <= FE + corr, and 2 int boxC(N = inf) = FE - (pi/6L^2) int g^2 "
    "to 1e-7 (Casimir; independent mode sum, not the json)",
    fe2_n - corrA <= s_box <= fe2_n + corrA and abs(s_box - (fe2_n - casA)) < 1e-7,
    {"2 int boxC(N=inf)": mp.nstr(s_box, 12), "FE": mp.nstr(fe2_n, 12), "corr (2pi/L) int u|Fg|^2": mp.nstr(corrA, 12),
     "FE - (pi/6L^2) int g^2": mp.nstr(fe2_n - casA, 12), "Lean bound FE + corr": mp.nstr(fe2_n + corrA, 12)})
kz = sp.symbols("k", positive=True, integer=True)
chk("B5 Casimir: (1/2) sum_{n != 0} omega_n = (2pi/L) zeta(-1) = -pi/(6L); density -pi/(6L^2)",
    sp.simplify(2 * pi / L * sp.zeta(-1) + pi / (6 * L)) == 0)
# Euler-Maclaurin leading term: F(u) = 4 pi u int_u^inf phi, F'(0) = 4 pi int_0^inf phi = 2 pi int g^2
chk("B6 Euler-Maclaurin: F'(0)/12 with F(u) = 4pi u int_u^inf |Fg|^2 equals (pi/6) int g^2 (gA, exact)",
    sp.simplify(4 * pi * sp.integrate(phiA, (xi, 0, oo), conds="none") / 12 - pi / 6 * gA2) == 0)

# ---------------------------------------------------------------- 6. witness: Lean's closed form, recomputed
Ff = sp.lambdify(xi, F_mathlib(gA**2), "mpmath")
Fv, Fm, G0 = Ff(mp.mpf(2) / Lv), Ff(-mp.mpf(2) / Lv), Ff(0)
s = 1 / (4 * abs(G0) + 1)
cc = s * mp.conj(Fv)
P = (1 / mp.sqrt(2)) * (2 * mp.pi / Lv) / mp.sqrt(2 * Lv * (2 * mp.pi / Lv))   # sqzAmp
E = (1 / (1 + 2 * abs(cc) ** 2)) * 2 * P**2 * (-2 * cc * Fv - 2 * mp.conj(cc) * Fm + 8 * mp.conj(cc) * cc * G0)
null_bound = fe2_n / 2 + corrA / 2
chk("S1 squeezed witness (Lean sqzEnergy, sqzCoef, sqzAmp, n = +1), gA, L = 10: Re E < 0, Im E = 0, "
    "-(FE + corr) <= Re E; the same number is the T_uu energy and >= -(FE/2 + corr/2)",
    mp.re(E) < 0 and abs(mp.im(E)) < 1e-18 and -(fe2_n + corrA) <= mp.re(E) and -null_bound <= mp.re(E),
    {"E": mp.nstr(mp.re(E), 12), "P^2 = pi/(2L^2)": mp.nstr(P**2 - mp.pi / (2 * Lv**2), 3),
     "Lean T00 bound": mp.nstr(-(fe2_n + corrA), 12), "Lean T_uu bound": mp.nstr(-null_bound, 12)})

# ---------------------------------------------------------------- 7. Fewster-Hollands: Schwarzian and anomaly
k = sp.Function("k")
V = sp.Function("V")
Vp = k(v) ** -2                         # V' = k^{-2}
Vpp, Vppp = sp.diff(Vp, v), sp.diff(Vp, v, 2)
schw = Vppp / Vp - sp.Rational(3, 2) * (Vpp / Vp) ** 2
chk("H1 Schwarzian of V' = k^{-2}: {V,v} = V'''/V' - (3/2)(V''/V')^2 = -2 k''/k (generic k > 0; Lean schwarzian_reparam)",
    sp.simplify(schw + 2 * sp.diff(k(v), v, 2) / k(v)) == 0)
chk("H2 k^2 {V,v} = -2 k k'' (so, after IBP with k' of compact support, int k^2{V} = 2 int k'^2) and "
    "-(c/24pi) * 2 int k'^2 = -(c/12pi) int k'^2 (Lean integral_sq_mul_schwarzian, qei_fh_regularised)",
    sp.simplify(k(v) ** 2 * schw + 2 * k(v) * sp.diff(k(v), v, 2)) == 0
    and sp.simplify(c / (24 * pi) * 2 - c / (12 * pi)) == 0)
chk("H3 coherent profile (Lean qei_fh_attained): int k^2 (k''/k) = int k k'' = -int k'^2 when k' has compact "
    "support, from the symbolic IBP identity d(k k')/dv = k'^2 + k k''",
    sp.simplify(sp.diff(k(v) * sp.diff(k(v), v), v) - sp.diff(k(v), v) ** 2 - k(v) * sp.diff(k(v), v, 2)) == 0)

# ---------------------------------------------------------------- 8. null coordinates and DSNEC measure
uu, vv = sp.symbols("u v", real=True)
tt, xx2 = (uu + vv) / 2, (vv - uu) / 2
Jac = sp.Matrix([[sp.diff(tt, uu), sp.diff(tt, vv)], [sp.diff(xx2, uu), sp.diff(xx2, vv)]]).det()
chk("N1 (t, x) = ((u+v)/2, (v-u)/2): t - x = u, t + x = v, |d(t,x)/d(u,v)| = 1/2 "
    "(Lean dsnecEnergy integrates du dv; in the measure dt dx the DSNEC bound is halved; FFK DSNEC.tex:148)",
    sp.simplify(tt - xx2 - uu) == 0 and sp.simplify(tt + xx2 - vv) == 0 and abs(Jac) == sp.Rational(1, 2))
chk("N2 X_u = (X_t - X_x)/sqrt2 = d_u phi and X_v = (X_t + X_x)/sqrt2 = d_v phi with X = d phi/sqrt2, "
    "d_u = (d_t - d_x)/2; T00 = X_t^2 + X_x^2 = X_u^2 + X_v^2 (amplitude identity)",
    sp.simplify(((sp.Symbol("Pt") - sp.Symbol("Px")) / sp.sqrt(2)) ** 2 + ((sp.Symbol("Pt") + sp.Symbol("Px")) / sp.sqrt(2)) ** 2
                - sp.Symbol("Pt") ** 2 - sp.Symbol("Px") ** 2) == 0
    and sp.simplify((1 / sp.sqrt(2)) * (sp.Symbol("a") / sp.sqrt(2) - sp.Symbol("b") / sp.sqrt(2))
                    - (sp.Symbol("a") - sp.Symbol("b")) / 2) == 0)

out = {"checks": checks, "values": values, "n_checks": len(checks), "all_true": all(checks.values()),
       "note": "independent of qei_checks.py and of the Lean proofs; see articulo/LEDGER.md"}
p = pathlib.Path(__file__).with_suffix(".json")
p.write_text(json.dumps(out, indent=1, ensure_ascii=False))
print(f"{sum(checks.values())}/{len(checks)} True -> {p}")
