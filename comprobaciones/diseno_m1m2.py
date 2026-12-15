"""Design checks of the box (QEI_M1, QEI_Fourier, QEI_M2): every identity those Lean files state,
re-derived independently in Mathlib's Fourier convention

    F h (xi) = int h(t) exp(-2 pi i t xi) dt        (Mathlib Real.fourier_real_eq_integral_exp_smul)

Nothing is copied from the papers: the papers' constants are only compared at the end.
Run (from the parent directory of comprobaciones/):
  uv run --with sympy --with mpmath --with numpy python -I comprobaciones/diseno_m1m2.py
Writes comprobaciones/diseno_m1m2.json; every entry of "checks" must be True.
"""
import json
import pathlib
import time

import mpmath as mp
import numpy as np
import sympy as sp

mp.mp.dps = 30
T0 = time.time()
checks, values = {}, {}


def chk(name, ok, val=None):
    checks[name] = bool(ok)
    if val is not None:
        values[name] = val
    print(f"[{time.time()-T0:6.1f}s] {bool(ok)}  {name}" + (f"   ({val})" if val is not None else ""), flush=True)


t, xi, beta = sp.symbols("t xi beta", real=True)
sig, L, tau = sp.symbols("sigma L tau", positive=True)
pi, I = sp.pi, sp.I


def F(h):
    """Mathlib convention, symbolic."""
    return sp.simplify(sp.integrate(h * sp.exp(-2 * pi * I * t * xi), (t, -sp.oo, sp.oo), conds="none"))


# ---------------------------------------------------------------- test functions
# gA is real, NOT even and changes sign: catches every sign / conjugation slip.
gA = (1 + t / 2) * sp.exp(-t**2 / 2)
# gG: g^2 is the normal density of width sigma (the "Gaussian sampling" of the papers).
gG = (2 * pi * sig**2) ** sp.Rational(-1, 4) * sp.exp(-t**2 / (4 * sig**2))

FgA = F(gA)
FfA = F(gA**2).subs(xi, beta)  # F(g^2)(beta)
FgG = F(gG)
chk("F gA closed form = sqrt(2pi) e^{-2pi^2 xi^2}(1 - i pi xi)",
    sp.simplify(FgA - sp.sqrt(2 * pi) * sp.exp(-2 * pi**2 * xi**2) * (1 - I * pi * xi)) == 0)

FgA_n = sp.lambdify(xi, FgA, "mpmath")
FfA_n = sp.lambdify(beta, FfA, "mpmath")
gA_n = sp.lambdify(t, gA, "mpmath")

# ---------------------------------------------------------------- M2 (a): hermitian symmetry
chk("M2a hermitian symmetry: F g(-xi) = conj F g(xi) for real g (gA)",
    sp.simplify(FgA.subs(xi, -xi) - sp.conjugate(FgA)) == 0)

# ---------------------------------------------------------------- M2 (b): modulated Parseval
# int conj(F g(a - xi)) F g(b - xi) dxi = F(g^2)(b - a)
worst = 0
for a_, b_ in [(0.3, 1.1), (-0.7, 0.4), (1.5, 1.5), (0.25, -2.0)]:
    lhs = mp.quad(lambda x: mp.conj(FgA_n(a_ - x)) * FgA_n(b_ - x), [-mp.inf, 0, mp.inf])
    rhs = FfA_n(b_ - a_)
    worst = max(worst, abs(lhs - rhs))
chk("M2b modulated Parseval  int conj(Fg(a-xi)) Fg(b-xi) = F(g^2)(b-a)  (4 pairs, gA; 30-digit quadrature)", worst < 1e-15,
    f"max err {mp.nstr(worst, 3)}")

# ---------------------------------------------------------------- mode normalisation (box model)
# phi(t,x) = sum_{n != 0} (2 L w_n)^{-1/2} (a_n e^{-i w_n t + i k_n x} + h.c.),  k_n = 2 pi n / L, w_n = |k_n|
# a, ad are commuting symbols: products are read as normal ordered.
x = sp.symbols("x", real=True)
ns = [-2, -1, 1, 2]
a = {n: sp.Symbol(f"a{n}") for n in ns}
ad = {n: sp.Symbol(f"ad{n}") for n in ns}
k = {n: 2 * pi * n / L for n in ns}
w = {n: 2 * pi * abs(n) / L for n in ns}
phi = sum((a[n] * sp.exp(-I * w[n] * t + I * k[n] * x) + ad[n] * sp.exp(I * w[n] * t - I * k[n] * x))
          / sp.sqrt(2 * L * w[n]) for n in ns)
T00 = sp.expand((sp.diff(phi, t) ** 2 + sp.diff(phi, x) ** 2) / 2)
H = sp.simplify(sum(sp.integrate(term, (x, 0, L)) for term in sp.Add.make_args(T00)))
chk("box: int_0^L :T00: dx = sum_n w_n ad_n a_n (normalisation (2Lw)^{-1/2} right)",
    sp.simplify(H - sum(w[n] * ad[n] * a[n] for n in ns)) == 0)
# X_t = phi_t / sqrt2, X_x = phi_x / sqrt2 at x = 0 : coefficient p of a_n e^{-i w_n t}
for n in [1, -2]:
    pt = -I * w[n] / sp.sqrt(2) / sp.sqrt(2 * L * w[n])
    px = I * k[n] / sp.sqrt(2) / sp.sqrt(2 * L * w[n])
    s = sp.simplify(sp.Abs(pt) ** 2 + sp.Abs(px) ** 2)
    nu = abs(n) / L  # frequency in cycles, Mathlib convention
    chk(f"box: |p_t|^2+|p_x|^2 = pi nu_n / L  (n={n})", sp.simplify(s - pi * nu / L) == 0)

# ---------------------------------------------------------------- M1/M2 (c): unsplitting, finite modes
# X(t) = sum_k (p_k e^{-2 pi i nu_k t} a_k + conj p_k e^{2 pi i nu_k t} a_k^*)
# O_xi = sum_k (x_k a_k + y_k a_k^*),  x_k = p_k Fg(nu_k - xi),  y_k = conj(p_k) Fg(-nu_k - xi)
# omega: ANY linear functional (values M = <a^* a>, P = <a a>, Pd = <a^* a^*> independent).
rng = np.random.default_rng(17)
N = 3
nu = [mp.mpf(v) for v in [0.35, 0.8, 1.3]]
p = [mp.mpc(*rng.normal(size=2)) for _ in range(N)]
Mm = [[mp.mpc(*rng.normal(size=2)) for _ in range(N)] for _ in range(N)]
P = [[mp.mpc(*rng.normal(size=2)) for _ in range(N)] for _ in range(N)]
Pd = [[mp.mpc(*rng.normal(size=2)) for _ in range(N)] for _ in range(N)]
for j in range(N):
    for kk in range(N):  # symmetric P, Pd (a_j a_k = a_k a_j)
        P[kk][j] = P[j][kk]
        Pd[kk][j] = Pd[j][kk]


def e(n_, tt):
    return mp.e ** (-2j * mp.pi * nu[n_] * tt)


def omega_nX2(tt):  # omega(:X(t)^2:)
    s_ = 0
    for j in range(N):
        for kk in range(N):
            s_ += p[j] * p[kk] * e(j, tt) * e(kk, tt) * P[j][kk]
            s_ += mp.conj(p[j]) * mp.conj(p[kk]) * mp.conj(e(j, tt) * e(kk, tt)) * Pd[j][kk]
            s_ += mp.conj(p[j]) * p[kk] * mp.conj(e(j, tt)) * e(kk, tt) * Mm[j][kk]
            s_ += p[j] * mp.conj(p[kk]) * e(j, tt) * mp.conj(e(kk, tt)) * Mm[kk][j]
    return s_


def xy(z):
    xs = [p[j] * FgA_n(nu[j] - z) for j in range(N)]
    ys = [mp.conj(p[j]) * FgA_n(-nu[j] - z) for j in range(N)]
    return xs, ys


def omega_nord(z):  # omega(nord(star O_xi, O_xi)), star O = (conj y, conj x)
    xs, ys = xy(z)
    s_ = 0
    for j in range(N):
        for kk in range(N):
            s_ += mp.conj(ys[j]) * xs[kk] * P[j][kk]
            s_ += mp.conj(ys[j]) * ys[kk] * Mm[kk][j]
            s_ += mp.conj(xs[j]) * xs[kk] * Mm[j][kk]
            s_ += mp.conj(xs[j]) * ys[kk] * Pd[j][kk]
    return s_


lhs = mp.quad(lambda tt: gA_n(tt) ** 2 * omega_nX2(tt), [-mp.inf, -3, 0, 3, mp.inf])
rhs = mp.quad(omega_nord, [-mp.inf, -2, 0, 2, mp.inf])
chk("M2c unsplitting: int g^2 omega(:X^2:) dt = int omega(nord(O_xi^*, O_xi)) dxi (any linear omega)",
    abs(lhs - rhs) < 1e-15 * abs(lhs) and abs(lhs) > 1e-3,
    f"lhs = {mp.nstr(lhs, 15)}, rhs = {mp.nstr(rhs, 15)}")

# evenness O_{-xi} = star O_xi  <=>  x_k(-xi) = conj y_k(xi)
ev = max(abs(xy(-z)[0][j] - mp.conj(xy(z)[1][j])) for z in [0.2, 0.9, 2.4] for j in range(N))
chk("M1 folding: O_{-xi} = star O_xi (x_k(-xi) = conj y_k(xi))", ev < 1e-25)
# with a hermitian omega (M hermitian, Pd = conj P) the integrand is even
Mh = [[(Mm[j][kk] + mp.conj(Mm[kk][j])) / 2 for kk in range(N)] for j in range(N)]
Mm_bak, Pd_bak = Mm, Pd
Mm, Pd = Mh, [[mp.conj(P[j][kk]) for kk in range(N)] for j in range(N)]
evh = max(abs(omega_nord(z) - omega_nord(-z)) for z in [0.2, 0.9, 2.4])
chk("M1 folding: h(xi) = omega(nord(O*,O)) is even for hermitian omega", evh < 1e-20)
Mm, Pd = Mm_bak, Pd_bak

# ---------------------------------------------------------------- M2 (d): c-number Tonelli step
phiA = lambda u: abs(FgA_n(u)) ** 2  # noqa: E731
lhs = mp.quad(lambda z: mp.quad(lambda kap: kap * phiA(kap + z), [0, 1, mp.inf]), [0, 1, mp.inf])
rhs = mp.quad(lambda u: u**2 * phiA(u), [0, 1, mp.inf]) / 2
chk("M2d Tonelli: int_0^inf int_0^inf kappa phi(kappa+xi) = (1/2) int_0^inf u^2 phi(u)", abs(lhs - rhs) < 1e-18)

# ---------------------------------------------------------------- M2 (e): main constant, Mathlib convention
# continuum vacuum c-number: C = 4 pi int_0^inf dxi int_0^inf dkappa kappa |Fg(kappa+xi)|^2  ==  (1/4pi) int g'^2
for name, g, Fg in [("gA", gA, FgA), ("gaussian sigma=1", gG.subs(sig, 1), FgG.subs(sig, 1))]:
    Fg_n = sp.lambdify(xi, Fg, "mpmath")
    ph = lambda u: abs(Fg_n(u)) ** 2  # noqa: E731
    C = 4 * mp.pi * mp.quad(lambda u: u**2 * ph(u), [0, 1, mp.inf]) / 2  # via M2d
    rhs = mp.mpf(sp.N(sp.integrate(sp.diff(g, t) ** 2, (t, -sp.oo, sp.oo)) / (4 * pi), 40))
    full = mp.pi * mp.quad(lambda u: u**2 * ph(u), [-mp.inf, 0, mp.inf])
    chk(f"M2e constant: 4pi intint kappa|Fg(kappa+xi)|^2 = pi int_R xi^2|Fg|^2 = (1/4pi) int g'^2 ({name})",
        abs(C - rhs) < 1e-20 and abs(full - rhs) < 1e-20, mp.nstr(rhs, 12))

# ---------------------------------------------------------------- M2 (g): box bound with explicit 1/L correction
# C_box(L) = (4 pi / L) sum_{m>=1} nu_m Psi(nu_m),  nu_m = m/L,  Psi(k) = int_k^inf |Fg|^2
# claim: | C_box(L) - (1/4pi) int g'^2 | <= (2 pi / L) int_0^inf u |Fg(u)|^2
FgG1 = sp.lambdify(xi, FgG.subs(sig, 1), "mpmath")
phG = lambda u: abs(FgG1(u)) ** 2  # noqa: E731
FE = mp.mpf(1) / (16 * mp.pi)  # (1/4pi) int g'^2 with int g'^2 = 1/(4 sigma^2), sigma = 1
corr1 = 2 * mp.pi * mp.quad(lambda u: u * phG(u), [0, mp.inf])
box_rows = []
ok_all = True
for Lv in [0.5, 1, 2, 5, 20, 100]:
    Lv = mp.mpf(Lv)
    Psi = lambda kap: mp.quad(phG, [kap, mp.inf])  # noqa: E731
    Cb = 4 * mp.pi / Lv * mp.nsum(lambda m: (m / Lv) * Psi(m / Lv), [1, mp.inf])
    ok = abs(Cb - FE) <= corr1 / Lv + mp.mpf("1e-20")
    ok_all &= ok
    box_rows.append([float(Lv), float(Cb), float(FE), float(corr1 / Lv)])
chk("M2g box: |C_box(L) - FE| <= (2pi/L) int_0^inf u|Fg|^2 for L in {0.5,1,2,5,20,100} (gaussian sigma=1)",
    ok_all, box_rows)
chk("M2g box: C_box(100) within 1% of FE", abs(box_rows[-1][1] / box_rows[-1][2] - 1) < 0.01,
    box_rows[-1][1] / box_rows[-1][2])

# ---------------------------------------------------------------- exact infimum (Bogoliubov) vs proven bound
# Box, L = 10, modes n = +-1..+-20, fields X_t, X_x. H_g = sum_Q int g^2 :X_Q^2: is quadratic:
#   H = sum A_jk a_j^* a_k + 1/2 sum (B_jk a_j^* a_k^* + conj B_jk a_j a_k)
#   A_jk = 2 sum_Q conj p_j p_k Ff(nu_k - nu_j),  B_jk = 2 sum_Q conj p_j conj p_k Ff(-nu_j - nu_k)
#   inf over states = 1/2 (sum of positive eigenvalues of sigma3 M) - 1/2 tr A,  M = [[A,B],[conj B, conj A]]
def bogoliubov(Lv, Mmax, Ff, Fg):
    modes = [n for n in range(-Mmax, Mmax + 1) if n != 0]
    nuv = [abs(n) / Lv for n in modes]
    wv = [2 * np.pi * v for v in nuv]
    kv = [2 * np.pi * n / Lv for n in modes]
    ps = []
    for i in range(len(modes)):
        ps.append([-1j * wv[i] / np.sqrt(2) / np.sqrt(2 * Lv * wv[i]),
                   1j * kv[i] / np.sqrt(2) / np.sqrt(2 * Lv * wv[i])])
    n_ = len(modes)
    A = np.zeros((n_, n_), complex)
    B = np.zeros((n_, n_), complex)
    for j in range(n_):
        for kk in range(n_):
            for q in range(2):
                A[j, kk] += 2 * np.conj(ps[j][q]) * ps[kk][q] * complex(Ff(nuv[kk] - nuv[j]))
                B[j, kk] += 2 * np.conj(ps[j][q]) * np.conj(ps[kk][q]) * complex(Ff(-nuv[j] - nuv[kk]))
    Mbig = np.block([[A, B], [B.conj(), A.conj()]])
    evM = np.linalg.eigvalsh((Mbig + Mbig.conj().T) / 2)
    s3 = np.diag([1] * n_ + [-1] * n_)
    ev = np.linalg.eigvals(s3 @ Mbig)
    eps = np.sort(ev.real)[n_:]
    E0 = 0.5 * eps.sum() - 0.5 * np.trace(A).real
    # proven bound for this truncation: 2 int_0^inf sum_k (sum_Q |p|^2) |Fg(nu_k + xi)|^2
    cb = 0.0
    for i in range(n_):
        s2 = sum(abs(ps[i][q]) ** 2 for q in range(2))
        cb += 2 * s2 * float(mp.quad(lambda z: abs(Fg(nuv[i] + z)) ** 2, [0, mp.inf]))
    return E0, cb, float(evM.min())


FfG1 = sp.lambdify(beta, F(gG.subs(sig, 1) ** 2).subs(xi, beta), "mpmath")
bog = {}
for name, Ff, Fg in [("gA", FfA_n, FgA_n), ("gaussian sigma=1", FfG1, FgG1)]:
    E0, cb, mmin = bogoliubov(10.0, 20, Ff, Fg)
    bog[name] = {"inf_over_states": E0, "proven_bound": -cb, "ratio": E0 / -cb, "min_eig_M": mmin}
    chk(f"exact infimum >= proven bound, box L=10, 40 modes ({name})", mmin > -1e-12 and E0 >= -cb - 1e-12,
        bog[name])

# ---------------------------------------------------------------- sampling constants (Mathlib convention)
dg2_G = sp.simplify(sp.integrate(sp.diff(gG, t) ** 2, (t, -sp.oo, sp.oo)))
chk("gaussian: int g'^2 = 1/(4 sigma^2)", sp.simplify(dg2_G - 1 / (4 * sig**2)) == 0)
chk("gaussian: FE bound -(1/4pi) int g'^2 = -1/(16 pi sigma^2)", sp.simplify(dg2_G / (4 * pi) - 1 / (16 * pi * sig**2)) == 0)
chk("gaussian: Flanagan -(1/6pi) int g'^2 = -1/(24 pi sigma^2)", sp.simplify(dg2_G / (6 * pi) - 1 / (24 * pi * sig**2)) == 0)
corrG = sp.simplify(2 * pi * sp.integrate(xi * sp.Abs(FgG) ** 2, (xi, 0, sp.oo)))
chk("gaussian: box correction (2pi/L) int_0^inf u|Fg|^2 = 1/(sqrt(8 pi) sigma L)",
    sp.simplify(corrG - 1 / (sp.sqrt(8 * pi) * sig)) == 0, str(corrG))
lor = tau / (pi * (t**2 + tau**2))
dg2_L = sp.simplify(sp.integrate(sp.diff(sp.sqrt(lor), t) ** 2, (t, -sp.oo, sp.oo)))
chk("lorentzian g = sqrt(L_tau): int g'^2 = 1/(8 tau^2)", sp.simplify(dg2_L - 1 / (8 * tau**2)) == 0)
chk("lorentzian: FE -1/(32 pi tau^2), Flanagan -1/(48 pi tau^2), FR95 -1/(8 pi tau^2): FR/FE = 4, FR/Fl = 6",
    sp.simplify((1 / (8 * pi * tau**2)) / (dg2_L / (4 * pi))) == 4 and sp.simplify((1 / (8 * pi * tau**2)) / (dg2_L / (6 * pi))) == 6)

# ---------------------------------------------------------------- Flanagan <-> FE (c-number), f = g^2
G = sp.Function("g")(t)
chk("(f')^2/f = 4 (g')^2 for f = g^2 (where g != 0)", sp.simplify(sp.diff(G**2, t) ** 2 / G**2 - 4 * sp.diff(G, t) ** 2) == 0)

# ---------------------------------------------------------------- box vacuum vs Minkowski vacuum (outside Lean)
# zero-point energy 1/2 sum_{n != 0} w_n = (2 pi / L) sum_{n>=1} n  -> zeta(-1) regularisation
cas = sp.simplify(2 * pi / L * sp.zeta(-1))
chk("Casimir (zeta-regularised): E_0 = -pi/(6L), density -pi/(6 L^2)", sp.simplify(cas + pi / (6 * L)) == 0)

out = {"checks": checks, "values": values,
       "n_true": sum(checks.values()), "n_total": len(checks)}
path = pathlib.Path(__file__).with_suffix(".json")
path.write_text(json.dumps(out, indent=1, default=str, ensure_ascii=False))
print(f"{out['n_true']}/{out['n_total']} checks True -> {path.name}")
