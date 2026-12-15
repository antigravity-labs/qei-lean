"""Independent checks of the Lean statements (QEI): every algebraic statement of QEI_M1.lean re-derived
independently, with explicit Fock matrices (numpy) and SymPy, NOT by copying the Lean proof.

Run (from the directory that contains this script):
  python3 -I qei_checks.py > qei_checks.run.log
Writes qei_checks.json; every entry of "checks" must be True.

Lean statement  <->  check below
  CCRModes.toAlg_star          C1   (O_u)^dagger = O_{u.star}
  CCRModes.mul_eq_nord_add     C2   O_u O_v = :O_u O_v: + (sum_k x_k y'_k) 1
  CCRModes.nord_comm           C3   :O_u O_v: = :O_v O_u:
  CCRModes.state_nord_ge       C4   omega(:O* O:) + sum |y|^2 >= 0 (random states)  and C5 (sharp)
  CCRModes.nord_even_of_star   C6   O_{-xi} = (O_xi)* for the box form (window gA)
  fold_half_line               C7   symbolic example
  comm_pow_of_ccr              C8   a b^{n+1} - b^{n+1} a = (n+1) b^n  (a = d/dz, b = z)
  no_bounded_ccr               C9   tr[A,B] = 0 for matrices; truncated [a,a^dagger] != 1
  Fock.annih_creat_comm etc.   C10  Fock matrices: CCR, adjointness, vacuum values

Part 2 (QEI_Fourier.lean, QEI_M2.lean)  <->  checks D1..D14 (numpy grids + SymPy; the
window gA = (1 + t/2) e^{-t^2/2} is real, NOT even and changes sign, to catch sign/conjugation
errors that an even Gaussian would hide).  Convention of Mathlib: Fg(xi) = int e^{-2 pi i t xi} g.
  integral_conj_fourier_shift      D1   int conj Fg(a-xi) Fg(b-xi) dxi = F(g^2)(b-a)
  integral_norm_sq_deriv(2)        D2   int|g'|^2 = int (2 pi xi)^2|Fg|^2 ; int|g''|^2 = int (2 pi xi)^4|Fg|^2
  integral_Ioi_Ioi_pow             D3   int_0^inf int_0^inf k^n phi(k+xi) = 1/(n+1) int_0^inf u^{n+1} phi, n=1,3
  two_integral_vacC / vacC3        D4   2 int_0^inf vacC = (1/4pi) int|g'|^2 ; 2 int vacC3 = (1/16pi^2) int|g''|^2,
                                        AND equal to the SOURCE formulas bound.tex:447 and :489 (omega-convention).
                                        NOTE: FE98 assume the sampling function f EVEN
                                        (bound.tex:214-216); gA is NOT even and Lean does not assume parity (only
                                        g real, as in Fewster 2012, AEI2012:1225-1288).  D4 therefore evaluates the
                                        FE98 FORMULA outside FE98's parity hypothesis: it checks the constant, not
                                        FE98's theorem; the parity-free statement is Fewster 2012's.
  vacC3_eq_integral_R3             D5   3+1 box weight pi|n|/L^4 (symbolic) and lattice Riemann sum -> vacC3
  boxP, box_weight, boxMode_*      D6   |p_t|^2+|p_x|^2 = pi|n|/L^2 ; p's are the derivatives of the mode function
  unsplit (S1, finitely many modes) D7  int g^2 w(:X^2:) dt = int sum_q w(:O*O:) dxi, random modes, random LINEAR w
  smearForm_x/y_eq_integral        D8   O_q(xi) coefficients = int g(t) e^{2 pi i xi t} X_q(t) dt
  smearForm_cnumber, box_cnumber_eq D9  sum_{q,k}|y|^2 = boxC (box modes)
  box_cnumber_le                   D10  2 int_0^inf boxC <= FE + (2pi/L) int_0^inf u|Fg|^2, L in {0.5,..,100}, N up to 2000
  (numerical only)                 D11  2 int boxC(L, N large) -> FE  as L -> infinity.  This is STRONGER than
                                        qei_box_bound_tendsto (which is the trivial limit a/L -> 0 of the bound's
                                        constant); its Lean counterpart is two_integral_boxC_tendsto (QEI_M3, D16).
  constants for concrete windows   D12  Gaussian and Lorentzian: FE, Flanagan, Ford-Roman, 3+1, box correction
  flanagan_integrand               D13  (f')^2/f = 4 g'^2 with f = g^2 ; Flanagan/FE = 2/3 for every window
  qei_box_1p1 vs exact minimum     D14  Bogoliubov minimum over ALL states of the box H_g >= proven bound.
                                        NOTE: D14 READS the infimum from comprobaciones/
                                        diseno_m1m2.json (computed there by Bogoliubov diagonalisation); it does
                                        not recompute it here.

Part 3 (QEI_M3.lean)  <->  checks D15..D17
  box_cnumber_ge                   D15  2 int boxC >= FE - (2pi/L) int u|Fg|^2 - 2pi int_{(N+1)/L}^inf u^2|Fg|^2
  two_integral_boxC_tendsto        D16  N = floor(L^2): 2 int boxC(L, N) -> FE, squeezed between the two Lean bounds
  box_energy_neg (+ _eventually)   D17  squeezed Fock state (|0> + c sqrt2 |2_{+1}>)/sqrt r, modes n = +-1, explicit
                                        Fock matrices and t-quadrature of int g^2 <:T00:> : matches the closed form
                                        K(-4 + 8 s G) of the Lean proof, Re E < 0, and Re E >= qei_box_1p1's bound.
                                        NOTE: D17 is independent of the Lean PROOF (Fock matrices,
                                        t-quadrature) but uses the SAME mode amplitudes p_t, p_x, i.e. the same
                                        convention as boxP.  The independent anchor of that normalisation is
                                        "int_0^L :T00: dx = sum w a^dagger a" in comprobaciones/diseno_m1m2.py.
                                        E is 10 % of the Lean bound (|E| = O(1/L^2), bound O(1)): content,
                                        not near-saturation.

Cylinder bounds (QEI_M3.lean section 3)  <->  checks D18, D18b, D19
  (numerical, vs literature)       D18  Fewster-Teo 1999 cylinder bound WITHOUT the floor approximation (full
                                        mode sum, any f >= 0; formula QIc, fuentes/fewster-teo-1999/QI.tex:286-290),
                                        computed in FT's own convention with explicit modes, lies between the Lean
                                        bounds FE -+ (2pi/L) int u|Fg|^2 for L = 0.5..100 and equals 2 int boxC
                                        (N = inf).  Shows the real size of the box correction (O(1/L^2), Lean's is
                                        O(1/L)).  NOTE: this is FT99's BOUND, not the minimum of
                                        the energy over states (the true infimum is smaller still: E8 / D14).
  (analytic anchor)                D18b FT99 mode sum for FT's own sample = Ford-Roman 1995 cylinder bound.
  (analytic + mpmath)             D18c the real box correction is the CASIMIR energy:
                                        2 int boxC(N = inf) - FE = -(pi/6L^2) int g^2 + o(1/L^2)
                                        (Euler-Maclaurin; for real Schwartz g the remainder is smaller than any
                                        power of 1/L).  mpmath (30 digits, closed-form / quad tails, NOT the D18
                                        grids) for gG and gP, plus the FR95 cylinder bound expanded in 1/L.
  box_all_modes_sqz                D19  squeezed state with 4 modes (n = +-1, +-2): E_1 = E_2 = closed form, with the
                                        FULL two-point matrices <a_j a_k>, <a_j^dagger a_k>, <a_j^dagger a_k^dagger>
                                        (j != k included), cross-checked pointwise in t against
                                        <psi|X^2|psi> - <0|X^2|0>; control: a two-mode state where j != k matters.

Extension E1 (QEI_CFT.lean, QEI_Schwarz.lean)  <->  checks E1-1..E1-9
  boxEnergyK_eq_sum, boxEnergyK_sqz  E1-1 K = 2 bosons, Fock matrices, pointwise anchor <psi|X^2|psi> - <0|X^2|0>:
                                        additivity; one boson squeezed = D17 closed form; X7 control (shared
                                        amplitudes measure another quantity).  = Y2 of the design notes.
  energy_multi_eq_sum              E1-2 Lean's mode-sum formula with block amplitudes and ALL cross-boson two-point
                                        entries = pointwise anchor (T00 and T_uu).
  chiralP_*, chiral_cnumber_eq     E1-3 p_u = (p_t - p_x)/sqrt2; 0 on left movers; null c-number = boxC/2.
  nullEnergyK_sqz, *_K bounds      E1-4 null energy of the squeezed right mover = T00 energy < 0; both K-bounds hold.
                                        = Y1 of the design notes (with the K-boson field).
  fh_const_fourier, fe_chiral_*    E1-5 constants in Mathlib's Fourier convention.
  schwarzian_reparam               E1-6 SymPy, generic k.
  regK_* (FH Lemma 4.2, X6b)       E1-7 mpmath with the explicit bump exp(1 - 1/(1 - v^2)): splice, FH's form of H,
                                        pointwise derivative bound, D_eps <= |supp g|, int k'^2 -> int g'^2.
  CFTQEIHyp.coherent, *_neg        E1-8 coherent witness E(beta^2) < 0 and >= the FH bound (= Y4); ground-state identity.
  qei_fh_attained, *_nonconst      E1-9 int k k'' = -int k'^2 for the regularised window; k not constant.
  (Y3, the DSNEC, belongs to E2.)

Extension E2 (QEI_Null.lean)  <->  checks E2-1..E2-7
  boxMode_hasDerivAt_u/v, *_eq, nullP*  E2-1 mpmath numerical derivative of u_n(t,x) along (t+s/2, x-+s/2) at general
                                        points = p_{u,v} x phase; right movers depend on u, left on v; weights.
  boxEnergy_eq_null_add, qei_*_box     E2-2 random 4-mode state, pointwise anchor ||X psi||^2 - ||X 0||^2: E00 = E_uu + E_vv;
                                        all three box bounds hold.
  nullEnergy_congr_right               E2-3 same right movers, different left movers: same E_uu, different E_vv.
  null_energy_sqz_eq, *_left_sqz       E2-4 = Y1: squeezed n=+1 gives E_uu = sqzEnergy < 0, E_vv = 0; squeezed n=-1 the mirror.
  null(V)_cnumber_eq, qei_half_box     E2-5 c-numbers = boxC/2; half box bound for 4 L x 3 N.
  QEIHyp.nullSharp, *_of_interface     E2-6 int_R -vacC(|xi|)/2 = -(1/8pi) int g'^2 by direct quadrature.
  dsnecEnergy_eq, dsnec_box_1p1        E2-7 = Y3: 2D (u,v) quadrature with the field at (t,x) = ((u+v)/2,(v-u)/2).
  nullRayEnergy_eq                     E2-8 T_uu along the null rays v = v0 (pointwise Fock anchor).
  nullRayEnergyV_eq, qei_nullRay(V)_*  E2-9 T_vv along the null rays u = u0; both families >= the null bound.
Optimality of qei_fh_window for C_c^infty windows (QEI_Schwarz.lean section 11)  <->  check E1-15
  exists_cft_window_below, *_optimal   E1-15 g = C(v/l) k: int g'^2 = int k'^2 + (int C'^2)/l, E(g^2) fixed, c_eff -> 1.
"""
import hashlib
import json
import pathlib
import time

import numpy as np
import sympy as sp

T0 = time.time()
HERE = pathlib.Path(__file__).resolve().parent
checks, values = {}, {}


def chk(name, ok, val=None):
    checks[name] = bool(ok)
    if val is not None:
        values[name] = val
    print(f"[{time.time()-T0:6.1f}s] {bool(ok)}  {name}" + (f"   ({val})" if val is not None else ""), flush=True)


rng = np.random.default_rng(1717)

# ------------------------------------------------------------------ Fock matrices (truncated)
NMAX = 9          # occupations 0..NMAX-1 per mode
NMODES = 2
dim1 = NMAX
a1 = np.diag(np.sqrt(np.arange(1, NMAX)), k=1).astype(complex)   # a|n> = sqrt(n)|n-1>
I1 = np.eye(dim1)
a = [np.kron(a1, I1), np.kron(I1, a1)]                          # two modes
ad = [m.conj().T for m in a]
D = dim1 ** NMODES
Id = np.eye(D)
occ = np.array([[n0, n1] for n0 in range(NMAX) for n1 in range(NMAX)])
# "safe" block: total occupation <= NMAX - 3 -> no truncation artefact for quadratic operators
safe = np.where(occ.sum(axis=1) <= NMAX - 3)[0]


def rand_c(n):
    return rng.normal(size=n) + 1j * rng.normal(size=n)


def toAlg(x, y):
    return sum(x[k] * a[k] + y[k] * ad[k] for k in range(NMODES))


def star(x, y):  # LinForm.star : (x, y) -> (conj y, conj x)
    return np.conj(y), np.conj(x)


def nord(u, v):
    """explicit normal-ordered product, written independently: all a^dagger left of all a"""
    (x, y), (xp, yp) = u, v
    S = np.zeros((D, D), complex)
    for j in range(NMODES):
        for k in range(NMODES):
            S += x[j] * xp[k] * a[j] @ a[k]
            S += x[j] * yp[k] * ad[k] @ a[j]
            S += y[j] * xp[k] * ad[j] @ a[k]
            S += y[j] * yp[k] * ad[j] @ ad[k]
    return S


def blk(M):
    return M[np.ix_(safe, safe)]


worst1 = worst2 = worst3 = 0.0
for _ in range(50):
    u = (rand_c(NMODES), rand_c(NMODES))
    v = (rand_c(NMODES), rand_c(NMODES))
    worst1 = max(worst1, np.abs(toAlg(*u).conj().T - toAlg(*star(*u))).max())
    lhs = toAlg(*u) @ toAlg(*v)
    rhs = nord(u, v) + (u[0] @ v[1]) * Id
    worst2 = max(worst2, np.abs(blk(lhs - rhs)).max())
    worst3 = max(worst3, np.abs(nord(u, v) - nord(v, u)).max())
chk("C1 toAlg_star: (O_u)^dagger = O_{u.star}  (50 random forms, 2 modes)", worst1 < 1e-12, f"{worst1:.1e}")
chk("C2 mul_eq_nord_add: O_u O_v = :O_u O_v: + (sum x_k y'_k) 1  (safe block)", worst2 < 1e-11, f"{worst2:.1e}")
chk("C3 nord_comm: :O_u O_v: = :O_v O_u:", worst3 < 1e-11, f"{worst3:.1e}")

# ------------------------------------------------------------------ C4: positivity, random states
worst_neg, worst_im = np.inf, 0.0
for _ in range(400):
    u = (rand_c(NMODES), rand_c(NMODES))
    r = int(rng.integers(1, 5))
    V = np.zeros((D, r), complex)
    V[safe, :] = rng.normal(size=(len(safe), r)) + 1j * rng.normal(size=(len(safe), r))
    rho = V @ V.conj().T
    rho /= np.trace(rho).real
    val = np.trace(rho @ nord(star(*u), u)) + np.sum(np.abs(u[1]) ** 2)
    worst_neg = min(worst_neg, val.real)
    worst_im = max(worst_im, abs(val.imag))
chk("C4 state_nord_ge: Re[omega(:O*O:) + sum|y|^2] >= 0 and Im = 0  (400 random mixed states)",
    worst_neg > -1e-10 and worst_im < 1e-10, f"min {worst_neg:.3e}, max|Im| {worst_im:.1e}")

# ------------------------------------------------------------------ C5: the bound is attained (sharp)
# one mode, O = x a + y a^dagger with |x| > |y|: the squeezed state with O|psi> = 0 gives
# <psi|:O*O:|psi> = <psi|O*O|psi> - |y|^2 = -|y|^2, i.e. equality in state_nord_ge.
NB = 400
xs, ys = 1.0 + 0.3j, 0.55 - 0.2j
c = np.zeros(NB, complex)
c[0] = 1.0
for m in range(1, NB - 1):  # x sqrt(m+1) c_{m+1} + y sqrt(m) c_{m-1} = 0
    c[m + 1] = -(ys / xs) * np.sqrt(m / (m + 1)) * c[m - 1]
c /= np.linalg.norm(c)
ab = np.diag(np.sqrt(np.arange(1, NB)), k=1).astype(complex)
abd = ab.conj().T
O = xs * ab + ys * abd
Od = O.conj().T
nO = (abs(xs) ** 2) * abd @ ab + np.conj(xs) * ys * abd @ abd + np.conj(ys) * xs * ab @ ab \
    + (abs(ys) ** 2) * abd @ ab        # :O*O: with O* = conj x a^dagger + conj y a
val = (c.conj() @ nO @ c)
chk("C5 sharpness: squeezed state attains omega(:O*O:) = -|y|^2 (|x|>|y|, 400 levels)",
    abs(val + abs(ys) ** 2) < 1e-10, f"{val.real:.12f} vs {-abs(ys)**2:.12f}")

# ------------------------------------------------------------------ C6: O_{-xi} = (O_xi)* for real g
t, xi, nu = sp.symbols("t xi nu", real=True)
p = sp.Symbol("p")  # complex mode coefficient
gA = (1 + t / 2) * sp.exp(-t**2 / 2)   # real, NOT even, changes sign
FgA = sp.simplify(sp.integrate(gA * sp.exp(-2 * sp.pi * sp.I * t * xi), (t, -sp.oo, sp.oo), conds="none"))


def Fg(z):
    return FgA.subs(xi, z)


x_k = lambda s: p * Fg(nu - s)                      # x_k(xi) = p_k Fg(nu_k - xi)
y_k = lambda s: sp.conjugate(p) * Fg(-nu - s)       # y_k(xi) = conj p_k Fg(-nu_k - xi)
d1 = sp.simplify(sp.expand_complex(x_k(-xi) - sp.conjugate(y_k(xi))))
d2 = sp.simplify(sp.expand_complex(y_k(-xi) - sp.conjugate(x_k(xi))))
chk("C6 hO for the box form (window gA): x(-xi) = conj y(xi), y(-xi) = conj x(xi)",
    d1 == 0 and d2 == 0)
# and the hypothesis is not automatic: it FAILS for a complex window (sanity of the check)
gC = (1 + sp.I * t / 2) * sp.exp(-t**2 / 2)
FgC = sp.simplify(sp.integrate(gC * sp.exp(-2 * sp.pi * sp.I * t * xi), (t, -sp.oo, sp.oo), conds="none"))
dC = sp.simplify(sp.expand_complex(p * FgC.subs(xi, nu + xi) - sp.conjugate(sp.conjugate(p) * FgC.subs(xi, -nu - xi))))
chk("C6' control: the same identity fails for a complex window (1 + i t/2) e^{-t^2/2}", dC != 0)

# ------------------------------------------------------------------ C7: folding (symbolic example)
s_ = sp.symbols("s", real=True)
h = sp.exp(-s_**2) * (1 - 3 * s_**2)          # even, changes sign
cc = 3 * s_**2 * sp.exp(-s_**2)               # h + c = e^{-s^2} >= 0
I_full = sp.integrate(h, (s_, -sp.oo, sp.oo))
I_half = sp.integrate(h, (s_, 0, sp.oo))
lhs7 = sp.simplify(I_full + 2 * sp.integrate(cc, (s_, 0, sp.oo)))
chk("C7 fold: int h = 2 int_0^inf h (even h) and int h + 2 int_0^inf c = sqrt(pi) >= 0",
    sp.simplify(I_full - 2 * I_half) == 0 and sp.simplify(lhs7 - sp.sqrt(sp.pi)) == 0, str(lhs7))

# ------------------------------------------------------------------ C8: comm_pow_of_ccr (a = d/dz, b = z)
z = sp.Symbol("z")
f = sp.Function("f")(z)
ok8 = True
for n in range(0, 7):
    lhs8 = sp.diff(z ** (n + 1) * f, z) - z ** (n + 1) * sp.diff(f, z)
    ok8 &= sp.simplify(lhs8 - (n + 1) * z ** n * f) == 0
chk("C8 comm_pow_of_ccr: [d/dz, z^{n+1}] = (n+1) z^n, n = 0..6", ok8)

# ------------------------------------------------------------------ C9: Wielandt-Wintner, finite dim
A9, B9 = rng.normal(size=(6, 6)), rng.normal(size=(6, 6))
tr9 = np.trace(A9 @ B9 - B9 @ A9)
comm1 = a1 @ a1.conj().T - a1.conj().T @ a1
chk("C9 finite dim: tr[A,B] = 0 != tr 1; truncated [a,a^dagger] = diag(1,..,1,-(N-1))",
    abs(tr9) < 1e-12 and np.allclose(np.diag(comm1)[:-1], 1) and np.isclose(comm1[-1, -1], -(NMAX - 1)),
    f"tr[A,B]={tr9:.1e}, last entry {comm1[-1,-1].real:.0f}")

# ------------------------------------------------------------------ C10: Fock witness values
vac = np.zeros(D, complex)
vac[0] = 1.0
ccr_err = 0.0
for j in range(NMODES):
    for k in range(NMODES):
        C = a[j] @ ad[k] - ad[k] @ a[j]
        ccr_err = max(ccr_err, np.abs(blk(C - (1.0 if j == k else 0.0) * Id)).max())
        ccr_err = max(ccr_err, np.abs(a[j] @ a[k] - a[k] @ a[j]).max())
v_aad = vac @ a[0] @ ad[0] @ vac
v_ada = vac @ ad[0] @ a[0] @ vac
chk("C10 Fock: [a_j,a_k^dagger] = delta (safe block), [a_j,a_k] = 0, <0|a a^dagger|0> = 1, <0|a^dagger a|0> = 0",
    ccr_err < 1e-12 and abs(v_aad - 1) < 1e-14 and abs(v_ada) < 1e-14,
    f"ccr err {ccr_err:.1e}")

# ================================================================== MILESTONE M2
# Independent re-derivations (numpy grids, SymPy), NOT copies of the Lean proofs.
tS, xS = sp.symbols("t xi", real=True)
gA_s = (1 + tS / 2) * sp.exp(-tS**2 / 2)
FgA_s = sp.simplify(sp.integrate(gA_s * sp.exp(-2 * sp.pi * sp.I * tS * xS), (tS, -sp.oo, sp.oo), conds="none"))
FgA2_s = sp.simplify(sp.integrate(gA_s**2 * sp.exp(-2 * sp.pi * sp.I * tS * xS), (tS, -sp.oo, sp.oo), conds="none"))
gA_n = sp.lambdify(tS, gA_s, "numpy")
FgA_n = sp.lambdify(xS, FgA_s, "numpy")
FgA2_n = sp.lambdify(xS, FgA2_s, "numpy")
d1g = sp.diff(gA_s, tS)
d2g = sp.diff(gA_s, tS, 2)
I_d1 = sp.integrate(d1g**2, (tS, -sp.oo, sp.oo))       # int g'^2   (exact)
I_d2 = sp.integrate(d2g**2, (tS, -sp.oo, sp.oo))       # int g''^2  (exact)
FE1 = float(I_d1 / (4 * sp.pi))                        # (1/4pi) int g'^2
FE3 = float(I_d2 / (16 * sp.pi**2))                    # (1/16pi^2) int g''^2

XI = np.linspace(-4.0, 4.0, 16001)                     # |FgA| ~ e^{-2 pi^2 xi^2}: negligible beyond 4
TT = np.linspace(-14.0, 14.0, 56001)
trap = np.trapezoid


def simpson(y, x):
    """composite Simpson rule on a uniform grid with an odd number of points"""
    h = x[1] - x[0]
    return h / 3 * (y[0] + y[-1] + 4 * y[1:-1:2].sum() + 2 * y[2:-1:2].sum())

phi = lambda u: np.abs(FgA_n(u)) ** 2

# D1 modulated Parseval
err = 0.0
for _ in range(6):
    a_, b_ = rng.uniform(-1.5, 1.5, 2)
    lhs = trap(np.conj(FgA_n(a_ - XI)) * FgA_n(b_ - XI), XI)
    err = max(err, abs(lhs - FgA2_n(b_ - a_)))
chk("D1 integral_conj_fourier_shift: int conj Fg(a-xi) Fg(b-xi) dxi = F(g^2)(b-a)  (gA, 6 random pairs)",
    err < 1e-10, f"max err {err:.1e}")

# D2 Plancherel with derivatives (exact SymPy on both sides)
P1 = sp.integrate((2 * sp.pi * xS) ** 2 * sp.simplify(sp.expand_complex(FgA_s * sp.conjugate(FgA_s))), (xS, -sp.oo, sp.oo))
P2 = sp.integrate((2 * sp.pi * xS) ** 4 * sp.simplify(sp.expand_complex(FgA_s * sp.conjugate(FgA_s))), (xS, -sp.oo, sp.oo))
chk("D2 integral_norm_sq_deriv(2): int g'^2 = int (2 pi xi)^2|Fg|^2 and int g''^2 = int (2 pi xi)^4|Fg|^2 (exact)",
    sp.simplify(P1 - I_d1) == 0 and sp.simplify(P2 - I_d2) == 0, f"int g'^2 = {sp.nsimplify(I_d1)}, int g''^2 = {sp.nsimplify(I_d2)}")

# D3 Tonelli, n = 1 and n = 3 (2D grid, independent of the 1D formula)
K = np.linspace(0.0, 4.0, 4001)
inner = {n: np.array([simpson(K**n * phi(K + x), K) for x in K]) for n in (1, 3)}
U = np.linspace(0.0, 4.0, 40001)
ok3, rel3 = True, []
for n in (1, 3):
    lhs = simpson(inner[n], K)
    rhs = simpson(U ** (n + 1) * phi(U), U) / (n + 1)
    rel3.append(abs(lhs / rhs - 1))
    ok3 &= abs(lhs / rhs - 1) < 1e-6
chk("D3 integral_Ioi_Ioi_pow: int_0^inf int_0^inf k^n phi(k+xi) = 1/(n+1) int_0^inf u^{n+1} phi, n = 1, 3 (gA)",
    ok3, f"rel err {max(rel3):.1e}")

# D4 Fewster-Eveson constants, in Mathlib's convention AND against the SOURCE formulas
vac1 = 2 * np.pi * inner[1]            # vacC on the grid xi in [0, 4]
vac3 = 4 * np.pi**2 * inner[3]         # vacC3
two_int_vac1, two_int_vac3 = 2 * simpson(vac1, K), 2 * simpson(vac3, K)
# source (bound.tex:211, 447, 489): hat f(w) = int f e^{-i w t}; computed here by direct t-quadrature
W = np.linspace(0.0, 25.0, 2501)
ghat = np.array([trap(gA_n(TT) * np.exp(-1j * w * TT), TT) for w in W])
src1 = trap(W**2 * np.abs(ghat) ** 2, W) / (4 * np.pi**2)
src3 = trap(W**4 * np.abs(ghat) ** 2, W) / (16 * np.pi**3)
chk("D4 two_integral_vacC: 2 int_0^inf vacC = (1/4pi) int g'^2 = FE source bound.tex:447 (gA)",
    abs(two_int_vac1 / FE1 - 1) < 1e-6 and abs(src1 / FE1 - 1) < 1e-6, f"{two_int_vac1:.12f} | {FE1:.12f} | src {src1:.12f}")
chk("D4' two_integral_vacC3: 2 int_0^inf vacC3 = (1/16pi^2) int g''^2 = FE 4D source bound.tex:489-492 (gA)",
    abs(two_int_vac3 / FE3 - 1) < 1e-6 and abs(src3 / FE3 - 1) < 1e-6, f"{two_int_vac3:.12f} | {FE3:.12f} | src {src3:.12f}")

# D5 3+1: box weight and lattice Riemann sum -> vacC3 (independent of the radial formula)
Lb, nvec = sp.symbols("L n_norm", positive=True)
w3 = 2 * sp.pi * nvec / Lb                                  # omega = |k| = 2 pi |n| / L
amp3 = 1 / sp.sqrt(2 * Lb**3 * w3)                          # (2 L^3 omega)^{-1/2}
weight3 = sp.simplify((w3**2 + w3**2) * amp3**2 / 2)        # |p_t|^2 + sum_i |p_xi|^2 = (w^2 + |k|^2) amp^2 / 2
ok5a = sp.simplify(weight3 - sp.pi * nvec / Lb**4) == 0
Lnum, Nl = 30.0, 45
rng3 = np.arange(-Nl, Nl + 1)
n1, n2, n3 = np.meshgrid(rng3, rng3, rng3, indexing="ij")
nn = np.sqrt(n1**2 + n2**2 + n3**2).ravel()
nn = nn[nn > 0]
xi0 = 0.15
lattice = np.sum(np.pi * nn / Lnum**4 * phi(nn / Lnum + xi0))
radial = 4 * np.pi**2 * simpson(K**3 * phi(K + xi0), K)
chk("D5 3+1 box weight = pi|n|/L^4 (SymPy) and lattice sum_n pi|n|/L^4 phi(|n|/L+xi) ~ vacC3(xi) (L=30, |n_i|<=45)",
    ok5a and abs(lattice / radial - 1) < 0.01, f"weight {weight3}; lattice/radial = {lattice/radial:.5f}")

# D6 box modes 1+1: p's are derivatives of the mode function, weight pi|n|/L^2
tt_, xx_, Ls, ns = sp.symbols("t x L n", real=True)
wn = 2 * sp.pi * sp.Abs(ns) / Ls
kn = 2 * sp.pi * ns / Ls
u_n = 1 / sp.sqrt(2 * Ls * wn) * sp.exp(-sp.I * wn * tt_ + sp.I * kn * xx_)
p_t = (1 / sp.sqrt(2)) * (-sp.I * wn) / sp.sqrt(2 * Ls * wn)
p_x = (1 / sp.sqrt(2)) * (sp.I * kn) / sp.sqrt(2 * Ls * wn)
ok6 = True
for nval in (1, 2, -3):
    sub = {ns: nval, Ls: sp.Rational(7, 2)}
    ok6 &= sp.simplify((sp.diff(u_n, tt_).subs(xx_, 0) / sp.sqrt(2) - p_t * sp.exp(-sp.I * wn * tt_)).subs(sub)) == 0
    ok6 &= sp.simplify((sp.diff(u_n, xx_).subs(xx_, 0) / sp.sqrt(2) - p_x * sp.exp(-sp.I * wn * tt_)).subs(sub)) == 0
    wt = (sp.Abs(p_t) ** 2 + sp.Abs(p_x) ** 2).subs(sub)
    ok6 &= sp.simplify(wt - sp.pi * abs(nval) / sp.Rational(7, 2) ** 2) == 0
chk("D6 boxMode_hasDerivAt_t/x, box_weight: X_t = d_t phi/sqrt2, X_x = d_x phi/sqrt2 at x=0; |p_t|^2+|p_x|^2 = pi|n|/L^2",
    ok6)

# D7 unsplit (S1) with random modes and a random LINEAR functional (no positivity needed)
Kmod, Qc = 3, 2
nu7 = rng.uniform(0.1, 1.2, Kmod)
p7 = rng.normal(size=(Qc, Kmod)) + 1j * rng.normal(size=(Qc, Kmod))
Wst = rng.normal(size=(2, 2, Kmod, Kmod)) + 1j * rng.normal(size=(2, 2, Kmod, Kmod))
def Xc(q, s, j, t):   # fieldForm coefficients: s=0 -> a (p e^{-2 pi i nu t}), s=1 -> a^dagger
    return p7[q, j] * np.exp(-2j * np.pi * nu7[j] * t) if s == 0 else np.conj(p7[q, j]) * np.exp(2j * np.pi * nu7[j] * t)
def Oc(q, s, j, x):   # smearForm coefficients
    return p7[q, j] * FgA_n(nu7[j] - x) if s == 0 else np.conj(p7[q, j]) * FgA_n(-nu7[j] - x)
def Osc(q, s, j, x):  # coefficients of O*  : (x, y) -> (conj y, conj x)
    return np.conj(Oc(q, 1 - s, j, x))
lhs7 = 0j
rhs7 = 0j
for q in range(Qc):
    for j in range(Kmod):
        for k in range(Kmod):
            for s1 in (0, 1):
                for s2 in (0, 1):
                    lhs7 += Wst[s1, s2, j, k] * trap(gA_n(TT) ** 2 * Xc(q, s1, j, TT) * Xc(q, s2, k, TT), TT)
                    rhs7 += Wst[s1, s2, j, k] * trap(Osc(q, s1, j, XI) * Oc(q, s2, k, XI), XI)
chk("D7 unsplit: int g^2 w(sum_q :X_q^2:) dt = int sum_q w(:O_q* O_q:) dxi (3 modes, 2 components, random linear w)",
    abs(lhs7 - rhs7) < 1e-9 * max(1, abs(lhs7)), f"{lhs7:.10f} vs {rhs7:.10f}")

# D8 the smeared coefficients are the smeared field
err8 = 0.0
for x0 in (-0.7, 0.0, 0.45):
    for j in range(Kmod):
        for s in (0, 1):
            num = trap(gA_n(TT) * np.exp(2j * np.pi * x0 * TT) * Xc(0, s, j, TT), TT)
            err8 = max(err8, abs(num - Oc(0, s, j, x0)))
chk("D8 smearForm_x/y_eq_integral: O_q(xi) coefficients = int g(t) e^{2 pi i xi t} X_q(t) dt", err8 < 1e-10, f"{err8:.1e}")

# D9 box c-number: sum_{q,k} |y|^2 = boxC (modes n = +-(m+1), m < N)
L9, N9 = 3.0, 7
def boxC(x, L, N):
    m = np.arange(N)[:, None]
    return np.sum(2 * np.pi * (m + 1) / L**2 * phi((m + 1) / L + x), axis=0)
xs9 = np.array([0.0, 0.3, 1.1])
tot = np.zeros_like(xs9)
for m in range(N9):
    for sgn in (1, -1):
        n = sgn * (m + 1)
        w_ = 2 * np.pi * abs(n) / L9
        k_ = 2 * np.pi * n / L9
        for pq in ((-1j * w_) / np.sqrt(2) / np.sqrt(2 * L9 * w_), (1j * k_) / np.sqrt(2) / np.sqrt(2 * L9 * w_)):
            tot += np.abs(np.conj(pq) * FgA_n(-abs(n) / L9 - xs9)) ** 2
chk("D9 smearForm_cnumber / box_cnumber_eq: sum_{q,k} |y_{q,k}(xi)|^2 = boxC(xi)  (L=3, N=7, gA)",
    np.allclose(tot, boxC(xs9, L9, N9), rtol=1e-12, atol=0))

# D10 box bound, uniform in N
Ufine = np.linspace(0.0, 5.0, 200001)
phiU = phi(Ufine)
tail = np.concatenate([[0.0], np.cumsum((phiU[1:] + phiU[:-1]) / 2 * np.diff(Ufine))])
tail = tail[-1] - tail                                  # int_u^inf phi
mom1 = trap(Ufine * phiU, Ufine)
rows, ok10 = [], True
for L in (0.5, 1.0, 2.0, 5.0, 20.0, 100.0):
    corr = 2 * np.pi / L * mom1
    for N in (1, 10, int(5 * L) + 2):
        m = np.arange(1, N + 1)
        two_int = np.sum(4 * np.pi * m / L**2 * np.interp(m / L, Ufine, tail))
        ok10 &= two_int <= FE1 + corr + 1e-12
        rows.append([L, N, round(float(two_int), 10), round(float(FE1 + corr), 10)])
chk("D10 box_cnumber_le: 2 int_0^inf boxC <= FE + (2pi/L) int_0^inf u|Fg|^2  (gA; 6 L x 3 N)", ok10, rows[-3:])

# D11 limit L -> infinity of the box c-number
L11 = 400.0
m = np.arange(1, int(5 * L11) + 2)
two_int11 = np.sum(4 * np.pi * m / L11**2 * np.interp(m / L11, Ufine, tail))
chk("D11 (numerical only; stronger than qei_box_bound_tendsto; Lean counterpart two_integral_boxC_tendsto = D16): "
    "2 int boxC(L=400) within 0.5% of FE (gA)", abs(two_int11 / FE1 - 1) < 5e-3,
    f"ratio {two_int11/FE1:.6f}")

# D12 constants for concrete sampling functions (window g, sampling f = g^2)
sg, ta = sp.symbols("sigma tau", positive=True)
gG = (2 * sp.pi * sg**2) ** sp.Rational(-1, 4) * sp.exp(-tS**2 / (4 * sg**2))    # f = g^2 = N(0, sigma^2)
fL = ta / (sp.pi * (tS**2 + ta**2))                                              # Lorentzian (FR95)
gL = sp.sqrt(fL)
c = {}
c["gauss int g'^2"] = sp.simplify(sp.integrate(sp.diff(gG, tS) ** 2, (tS, -sp.oo, sp.oo)))
c["gauss int g''^2"] = sp.simplify(sp.integrate(sp.diff(gG, tS, 2) ** 2, (tS, -sp.oo, sp.oo)))
FgG = sp.simplify(sp.integrate(gG * sp.exp(-2 * sp.pi * sp.I * tS * xS), (tS, -sp.oo, sp.oo), conds="none"))
c["gauss box corr x L"] = sp.simplify(2 * sp.pi * sp.integrate(xS * sp.Abs(FgG) ** 2, (xS, 0, sp.oo)))
c["lor int g'^2"] = sp.simplify(sp.integrate(sp.simplify(sp.diff(gL, tS) ** 2), (tS, -sp.oo, sp.oo)))
c["lor int g''^2"] = sp.simplify(sp.integrate(sp.simplify(sp.diff(gL, tS, 2) ** 2), (tS, -sp.oo, sp.oo)))
ok12 = all([
    sp.simplify(c["gauss int g'^2"] - 1 / (4 * sg**2)) == 0,
    sp.simplify(c["gauss int g'^2"] / (4 * sp.pi) - 1 / (16 * sp.pi * sg**2)) == 0,                  # FE 1+1
    sp.simplify(c["gauss int g'^2"] / (6 * sp.pi) - 1 / (24 * sp.pi * sg**2)) == 0,                  # Flanagan
    sp.simplify(c["gauss box corr x L"] - 1 / (sp.sqrt(8 * sp.pi) * sg)) == 0,                        # box corr * L
    sp.simplify(c["lor int g'^2"] - 1 / (8 * ta**2)) == 0,
    sp.simplify(c["lor int g''^2"] / (16 * sp.pi**2) - sp.Rational(27, 2048) / (sp.pi**2 * ta**4)) == 0,  # bound.tex:497-499
    sp.simplify((1 / (8 * sp.pi * ta**2)) / (c["lor int g'^2"] / (4 * sp.pi)) - 4) == 0,             # FR95/FE = 4 (bound.tex:461-463)
])
c3G = sp.simplify(c["gauss int g''^2"] / (16 * sp.pi**2))
chk("D12 constants: Gaussian FE -1/(16 pi s^2), Flanagan -1/(24 pi s^2), box corr 1/(sqrt(8pi) s L), 3+1 FE; "
    "Lorentzian FE -1/(32 pi t^2), 3+1 FE -27/(2048 pi^2 t^4) (= bound.tex:497-499), FR95/FE = 4",
    ok12, {"gauss 3+1 FE": str(c3G), "gauss int g''^2": str(c["gauss int g''^2"]),
           "lor int g'^2": str(c["lor int g'^2"]), "lor int g''^2": str(c["lor int g''^2"])})

# D13 Flanagan <-> Fewster-Eveson: (f')^2/f = 4 g'^2, so (1/16pi) int f'^2/f = (1/4pi) int g'^2
gf = sp.Function("g")(tS)
ok13 = sp.simplify(sp.diff(gf**2, tS) ** 2 / gf**2 - 4 * sp.diff(gf, tS) ** 2) == 0
ratio = sp.simplify((sp.Rational(1, 24) / sp.pi * 4) / (sp.Rational(1, 4) / sp.pi))   # Flanagan (1/24pi)int f'^2/f vs FE
ok13 &= ratio == sp.Rational(2, 3)
fG = gG**2
ok13 &= sp.simplify(sp.integrate(sp.simplify(sp.diff(fG, tS) ** 2 / fG), (tS, -sp.oo, sp.oo)) - 4 * c["gauss int g'^2"]) == 0
chk("D13 flanagan_integrand: (f')^2/f = 4 g'^2 (f = g^2); Flanagan/FE = 2/3 for every window; Gaussian check",
    ok13, str(ratio))

# D14 the proven box bound vs the exact minimum over ALL states (Bogoliubov, comprobaciones/diseno_m1m2.json)
# The infimum is READ from diseno_m1m2.json, not recomputed here.
dj = json.loads((HERE / "comprobaciones" / "diseno_m1m2.json").read_text())
bog = dj["values"]["exact infimum >= proven bound, box L=10, 40 modes (gA)"]
lean_bound_L10 = -(FE1 + 2 * np.pi / 10.0 * mom1)     # right side of qei_box_1p1 for gA, L = 10
chk("D14 qei_box_1p1 is respected by the exact infimum over all states (gA, L=10; infimum read from diseno_m1m2.json)",
    bog["inf_over_states"] >= lean_bound_L10, f"inf {bog['inf_over_states']:.6f} >= Lean bound {lean_bound_L10:.6f}")
values["M2 numbers"] = {"FE1 (1/4pi) int gA'^2": FE1, "FE3 (1/16pi^2) int gA''^2": FE3,
                        "int_0^inf u |FgA|^2": float(mom1), "D10 rows [L, N, 2 int boxC, bound]": rows}

# ================================================================== PART 3 (QEI_M3)
# D15 box_cnumber_ge: lower bound with the cut-off tail
mom2 = trap(Ufine**2 * phiU, Ufine)
u2phi = Ufine**2 * phiU
tail2 = np.concatenate([[0.0], np.cumsum((u2phi[1:] + u2phi[:-1]) / 2 * np.diff(Ufine))])
tail2 = tail2[-1] - tail2                               # int_u^inf u^2 phi
rows15, ok15 = [], True
for L in (0.5, 1.0, 2.0, 5.0, 20.0, 100.0):
    corr = 2 * np.pi / L * mom1
    for N in (1, 3, 10, int(5 * L) + 2):
        m = np.arange(1, N + 1)
        two_int = np.sum(4 * np.pi * m / L**2 * np.interp(m / L, Ufine, tail))
        low = FE1 - corr - 2 * np.pi * np.interp((N + 1) / L, Ufine, tail2)
        ok15 &= two_int >= low - 1e-12 and two_int <= FE1 + corr + 1e-12
        rows15.append([L, N, round(float(low), 10), round(float(two_int), 10)])
chk("D15 box_cnumber_ge: FE - (2pi/L)int u|Fg|^2 - 2pi int_{(N+1)/L}^inf u^2|Fg|^2 <= 2 int boxC <= upper (gA; 6 L x 4 N)",
    ok15, rows15[-4:])

# D16 two_integral_boxC_tendsto with N(L) = floor(L^2): squeezed between the two Lean bounds
rows16, ok16 = [], True
for L in (2.0, 5.0, 20.0, 60.0):
    N = int(np.floor(L**2))
    m = np.arange(1, N + 1)
    two_int = np.sum(4 * np.pi * m / L**2 * np.interp(m / L, Ufine, tail))
    low = FE1 - 2 * np.pi / L * mom1 - 2 * np.pi * np.interp((N + 1) / L, Ufine, tail2)
    up = FE1 + 2 * np.pi / L * mom1
    ok16 &= low - 1e-12 <= two_int <= up + 1e-12
    rows16.append([L, N, round(float(low / FE1), 6), round(float(two_int / FE1), 6), round(float(up / FE1), 6)])
ok16 &= abs(rows16[-1][3] - 1) < 5e-3
chk("D16 two_integral_boxC_tendsto: N = floor(L^2), [lower, 2 int boxC, upper]/FE -> 1 (gA; L = 2, 5, 20, 60)",
    ok16, rows16)

# D17 box_energy_neg: an explicit Fock state with E < 0 (independent Fock-matrix computation)
# Independent of the Lean proof, but uses the SAME amplitudes p_t, p_x (convention of boxP); the
# independent anchor of that normalisation is int_0^L :T00: dx = sum w a^dagger a (comprobaciones/diseno_m1m2.py).
L17 = 10.0
nu17 = 1.0 / L17
w17 = 2 * np.pi * nu17
amps = {}                                               # amplitudes (p_t, p_x) of the modes n = +1, -1
for n in (1, -1):
    k_ = 2 * np.pi * n / L17
    amps[n] = ((-1j * w17) / np.sqrt(2) / np.sqrt(2 * L17 * w17), (1j * k_) / np.sqrt(2) / np.sqrt(2 * L17 * w17))
F17 = complex(FgA2_n(2 * nu17))                         # F(g^2)(2/L)
G17 = complex(FgA2_n(0.0))                              # F(g^2)(0) = int g^2
s17 = 1.0 / (4 * abs(G17) + 1)
c17 = s17 * np.conj(F17)
r17 = 1 + 2 * abs(c17) ** 2
NM = 9                                                  # occupation cut-off per mode (state lives in n <= 2)
a_1 = np.diag(np.sqrt(np.arange(1, NM)), 1).astype(complex)
I_1 = np.eye(NM)
aP, aM = np.kron(a_1, I_1), np.kron(I_1, a_1)            # modes n = +1 (squeezed) and n = -1
psi = np.zeros(NM * NM, complex)
psi[0] = 1.0
psi[2 * NM + 0] = c17 * np.sqrt(2)                      # |2_{+1}, 0_{-1}>
psi /= np.sqrt(r17)
ok17 = abs(np.vdot(psi, psi) - 1) < 1e-14
def ev(Op):
    return np.vdot(psi, Op @ psi)
E17 = 0.0
for n, aop in ((1, aP), (-1, aM)):
    ad = aop.conj().T
    for pq in amps[n]:
        # :X(t)^2: = p^2 e^{-2iwt} a^2 + 2|p|^2 a^dagger a + conj(p)^2 e^{2iwt} a^dagger^2
        A2, N1, D2 = ev(aop @ aop), ev(ad @ aop), ev(ad @ ad)
        integrand = gA_n(TT) ** 2 * (pq**2 * np.exp(-2j * w17 * TT) * A2 + 2 * abs(pq) ** 2 * N1
                                     + np.conj(pq) ** 2 * np.exp(2j * w17 * TT) * D2)
        E17 += simpson(integrand, TT)
P2 = w17 / (4 * L17)                                    # P^2 = omega/(4L)
K17 = 2 * P2 * abs(F17) ** 2 * s17 / r17
closed = K17 * (-4 + 8 * s17 * G17)
lean_bound_L17 = -(FE1 + 2 * np.pi / L17 * mom1)
ok17 &= abs(E17 - closed) < 1e-10 and E17.real < 0 and abs(E17.imag) < 1e-12 and E17.real >= lean_bound_L17
chk("D17 box_energy_neg: squeezed Fock state (gA, L=10, modes n=+-1): E (t-quadrature, Fock matrices) = "
    "K(-4+8sG) < 0 and >= qei_box_1p1 bound", ok17,
    f"E = {E17.real:.6e} (Im {E17.imag:.1e}) | closed form {closed.real:.6e} | Lean bound {lean_bound_L17:.6f}")
values["M3 numbers"] = {"D17 E": float(E17.real), "D17 closed form": float(closed.real),
                        "D17 Lean bound (L=10)": float(lean_bound_L17), "D17 s": s17, "D17 |F(g^2)(2/L)|": abs(F17)}

values["M3 numbers"]["D17 E / Lean bound"] = float(E17.real / lean_bound_L17)

# ================================================================== cylinder bounds (QEI_M3 section 3)
# D18 Fewster-Teo 1999 (gr-qc/9812032), their mode-sum BOUND on the cylinder of circumference L, computed
# WITHOUT the floor approximation (all modes n != 0, static observer), vs the Lean bounds.  (Note:
# this is FT99's bound, NOT the minimum of the energy over states; the true infimum is smaller still, E8/D14.)
# Source formula (QIc),
# fuentes/fewster-teo-1999/QI.tex:286-290:
#   rho >= -(1/pi) int_{w_min}^inf du |(f^{1/2})^(u)|^2 sum_{w_l <= u} (w_l^2/|g_tt| + (1/4) Lap)|U_l|^2,
# with (f^{1/2})^(w) = int f^{1/2}(t) e^{-i w t} dt (QI.tex:252-255) and f >= 0 (QI.tex:222).
# Cylinder: |g_tt| = 1, U_n = e^{i k_n x}/sqrt(2 w_n L), w_n = 2 pi |n|/L, so |U_n|^2 is constant
# (Lap|U_n|^2 = 0) and each mode contributes w_n/(2L).  Computed here in FT's OWN convention
# (rad/s, e^{-i w t}, direct t-quadrature of g^hat, explicit mode list), NOT via boxC.
# Windows g = f^{1/2} >= 0 (FT need f >= 0; gA changes sign and is NOT used here):
#   gG = e^{-t^2/2} (even), gP = (1 + t/2 + t^2/4) e^{-t^2/2} (positive, NOT even).
# The bounds are quadratic in g, so no normalisation is needed.
def ft_hat(gfun, W, T):
    """g^hat(w) = int g(t) e^{-i w t} dt (FT99 convention, QI.tex:252-255), Simpson in t"""
    gt = gfun(T)
    return np.array([simpson(gt * np.exp(-1j * w * T), T) for w in W])

T18 = np.linspace(-13.0, 13.0, 26001)
W18 = np.linspace(0.0, 14.0, 14001)                      # rad/s; |g^hat| < 1e-30 beyond 14 for these windows
rows18, ok18 = {}, True
win18 = {"gG = e^{-t^2/2}": sp.exp(-tS**2 / 2),
         "gP = (1 + t/2 + t^2/4) e^{-t^2/2}": (1 + tS / 2 + tS**2 / 4) * sp.exp(-tS**2 / 2)}
for name, gs in win18.items():
    gn = sp.lambdify(tS, gs, "numpy")
    FE_w = float(sp.integrate(sp.diff(gs, tS) ** 2, (tS, -sp.oo, sp.oo)) / (4 * sp.pi))       # (1/4pi) int g'^2
    Fg_w = sp.lambdify(xS, sp.simplify(sp.integrate(gs * sp.exp(-2 * sp.pi * sp.I * tS * xS),
                                                     (tS, -sp.oo, sp.oo), conds="none")), "numpy")
    mom1_w = trap(Ufine * np.abs(Fg_w(Ufine)) ** 2, Ufine)                                     # int_0^inf u|Fg|^2 (Mathlib conv.)
    gh2 = np.abs(ft_hat(gn, W18, T18)) ** 2                                                    # |g^hat(w)|^2, FT convention
    tailW = np.concatenate([[0.0], np.cumsum((gh2[1:] + gh2[:-1]) / 2 * np.diff(W18))])
    tailW = tailW[-1] - tailW                                                                  # int_w^inf |g^hat|^2
    rr = []
    for L in (0.5, 1.0, 2.0, 5.0, 10.0, 20.0, 50.0, 100.0):
        nmax = int(14.0 * L / (2 * np.pi)) + 1
        wn = 2 * np.pi * np.arange(1, nmax + 1) / L                                            # w_n, n = 1..nmax (and -n: x2)
        B_FT = (1 / np.pi) * 2 * np.sum(wn / (2 * L) * np.interp(wn, W18, tailW))              # sum over n = +-1, +-2, ...
        corr = 2 * np.pi / L * mom1_w
        lean_up, lean_low = FE_w + corr, FE_w - corr                                           # box_cnumber_le / _ge (N = inf)
        ok18 &= lean_low - 1e-9 <= B_FT <= lean_up + 1e-9
        rr.append({"L": L, "FT99 bound, full mode sum (cylinder)": round(float(B_FT), 9), "FE": round(FE_w, 9),
                   "Lean bound FE+corr": round(float(lean_up), 9),
                   "FT99/Lean": round(float(B_FT / lean_up), 5),
                   "(FT99-FE)/FE": round(float(B_FT / FE_w - 1), 6),
                   "Lean corr/FE": round(float(corr / FE_w), 6)})
    # convention cross-check: FT's mode sum equals 2 int_0^inf boxC (Mathlib convention, N = inf) at L = 3
    phiW = lambda u: np.abs(Fg_w(u)) ** 2
    pw = phiW(Ufine)
    tw = np.concatenate([[0.0], np.cumsum((pw[1:] + pw[:-1]) / 2 * np.diff(Ufine))])
    tw = tw[-1] - tw
    m = np.arange(1, int(5 * 3.0) + 2)
    two_int_box = np.sum(4 * np.pi * m / 3.0**2 * np.interp(m / 3.0, Ufine, tw))
    wn3 = 2 * np.pi * np.arange(1, int(14.0 * 3 / (2 * np.pi)) + 2) / 3.0
    B_FT3 = (1 / np.pi) * 2 * np.sum(wn3 / (2 * 3.0) * np.interp(wn3, W18, tailW))
    ok18 &= abs(B_FT3 / two_int_box - 1) < 2e-5           # two independent grids; linear interpolation of the tail ~4e-6
    gap50, gap100 = rr[6]["(FT99-FE)/FE"], rr[7]["(FT99-FE)/FE"]
    ok18 &= 3.5 < gap50 / gap100 < 4.5                     # true correction is O(1/L^2) (Lean's is O(1/L))
    rows18[name] = {"gap(L=50)/gap(L=100) [O(1/L^2) => 4]": round(gap50 / gap100, 4), "rows": rr, "L=3: FT99 mode sum vs 2 int boxC (Mathlib conv.)": [float(B_FT3), float(two_int_box)]}
chk("D18 Fewster-Teo 1999 cylinder bound without floor approximation (QIc, QI.tex:286-290; own convention, explicit modes; "
    "a BOUND, not the minimum over states) lies between "
    "the two Lean bounds FE -+ (2pi/L) int u|Fg|^2 for L = 0.5..100 (gG, gP), and equals 2 int boxC (N = inf)",
    ok18, {k: v["rows"][3] for k, v in rows18.items()})
values["D18 Fewster-Teo cylinder vs Lean"] = rows18

# D18b analytic anchor for the reading of (QIc): FT's sample f = (2/pi) t0^3/(t^2+t0^2)^2 (QI.tex:297-302,
# |(f^{1/2})^|^2 = 2 pi t0 e^{-2|w| t0}).  Mode sum in closed form: sum_{n != 0} (w_n/2L) e^{-2 w_n t0}
# = (pi/2L^2)/sinh^2(2 pi t0/L), which is Ford-Roman 1995's static cylinder bound
# (fuentes/ford-roman-1995/9410043.tex:522-525, -(pi/L^2)/[cosh(4 pi t0/L) - 1]); FT note the identity
# with Pfenning-Ford's Lorentzian bound (QI.tex:316-319).  L -> inf gives FE = 1/(8 pi t0^2).
# (This g = f^{1/2} ~ 1/(t^2+t0^2) is NOT Schwartz: Lean does not cover it; consistency check only.)
t0s, Ls, qs = sp.symbols("t0 L q", positive=True)
mm = sp.Symbol("m", integer=True, positive=True)
qv = sp.exp(-4 * sp.pi * t0s / Ls)
S_mode = 2 * sp.summation(2 * sp.pi * mm / Ls / (2 * Ls) * qs**mm, (mm, 1, sp.oo)).subs(qs, qv)  # n = +-m
closed_FT = sp.pi / (2 * Ls**2) / sp.sinh(2 * sp.pi * t0s / Ls) ** 2
closed_FR = sp.pi / Ls**2 / (sp.cosh(4 * sp.pi * t0s / Ls) - 1)
gT = sp.sqrt(2 / sp.pi) * t0s ** sp.Rational(3, 2) / (tS**2 + t0s**2)
FE_T = sp.simplify(sp.integrate(sp.diff(gT, tS) ** 2, (tS, -sp.oo, sp.oo)) / (4 * sp.pi))
ok18b = all(abs(complex(sp.N((S_mode - closed_FT).subs({t0s: a_, Ls: b_}), 30))) < 1e-25
            for a_, b_ in ((1, 1), (1, 3), (sp.Rational(1, 2), 10), (2, 7)))
ok18b &= sp.simplify((closed_FT - closed_FR).rewrite(sp.exp)) == 0
ok18b &= sp.simplify(sp.limit(closed_FT, Ls, sp.oo) - FE_T) == 0 and sp.simplify(FE_T - 1 / (8 * sp.pi * t0s**2)) == 0
chk("D18b FT99 mode sum for FT's own sample = (pi/2L^2)/sinh^2(2 pi t0/L) = Ford-Roman 1995 cylinder bound; "
    "L -> inf gives FE = 1/(8 pi t0^2)", ok18b, str(FE_T))

# D18c the real box correction is the CASIMIR energy density -pi/(6L^2) times int g^2.
# Derivation (Mathlib convention, phi = |Fg|^2, T(u) = int_u^inf phi, F(u) = 4 pi u T(u)):
#   2 int_0^inf boxC (N = inf) = (1/L) sum_{m>=1} F(m/L)       (E6 / D9, m = |n|)
#   Euler-Maclaurin at u = 0 (F(0) = 0):  = int_0^inf F - (B_2/2!) F'(0)/L^2 + sum_k (B_2k/(2k)!) F^(2k-1)(0)/L^2k
#   int_0^inf F = 2 pi int_0^inf u^2 phi = FE ; F'(0) = 4 pi T(0) = 2 pi int g^2 (Plancherel, phi even);
#   for real g, phi is even, so F^(2k-1)(0) = 4 pi (2k-1) T^(2k-2)(0) = -4 pi (2k-1) phi^(2k-3)(0) = 0 for k >= 2.
#   => 2 int boxC(N = inf) - FE = -(pi/6L^2) int g^2 + (remainder smaller than any power of 1/L).
# Per period x = uL = n + f: floor(x)(floor(x)+1) - x^2 = n(1-2f) - f^2 has MEAN -1/3; its effective
# weight at order 1/L^2 is -1/6 because the sawtooth n(1-2f) = x(1-2f) - f + 2f^2 contributes +1/6.
# Numerics: mpmath, 30 digits, tails in closed form (gG: pi^{3/2} erfc) or mp.quad (gP), NOT the D18 grids.
import mpmath as mp
mp.mp.dps = 30
nS, fS = sp.symbols("n f", real=True)
okc = sp.expand(nS * (nS + 1) - (nS + fS) ** 2 - (nS * (1 - 2 * fS) - fS**2)) == 0     # floor(x) = n, x = n + f
okc &= sp.integrate(nS * (1 - 2 * fS) - fS**2, (fS, 0, 1)) == sp.Rational(-1, 3)
okc &= sp.integrate(-fS + 2 * fS**2, (fS, 0, 1)) == sp.Rational(1, 6)                # sawtooth's net weight
okc &= sp.integrate(fS**2 - fS, (fS, 0, 1)) == sp.Rational(-1, 6)                   # effective weight
wS = sp.Symbol("w", real=True)
rows18c = {}
for name, gs in win18.items():
    I_g2 = sp.integrate(gs**2, (tS, -sp.oo, sp.oo))                                 # int g^2 (exact)
    FE_w = sp.integrate(sp.diff(gs, tS) ** 2, (tS, -sp.oo, sp.oo)) / (4 * sp.pi)    # (1/4pi) int g'^2 (exact)
    gh = sp.integrate(gs * sp.exp(-sp.I * wS * tS), (tS, -sp.oo, sp.oo), conds="none")   # FT convention
    gh2 = sp.lambdify(wS, sp.simplify(sp.expand_complex(gh * sp.conjugate(gh))), "mpmath")
    if name.startswith("gG"):
        tailf = lambda w: mp.pi ** 1.5 * mp.erfc(w)                                  # int_w^inf 2 pi e^{-v^2} dv
        okc &= sp.simplify(sp.expand_complex(gh * sp.conjugate(gh)) - 2 * sp.pi * sp.exp(-wS**2)) == 0
    else:
        tailf = lambda w, gh2=gh2: mp.quad(gh2, [w, w + 4, mp.inf])
    pred = -mp.pi / 6 * mp.mpf(sp.N(I_g2, 40))
    FEm = mp.mpf(sp.N(FE_w, 40))
    rr = []
    for L in (10, 20, 40):
        nmax = int(16 * L / (2 * mp.pi)) + 1                                         # |g^hat|^2 < 1e-100 beyond w = 16
        B = (1 / mp.pi) * 2 * mp.fsum((2 * mp.pi * n / L) / (2 * L) * tailf(2 * mp.pi * n / L) for n in range(1, nmax + 1))
        rr.append({"L": L, "L^2 (FT99 - FE)": mp.nstr(L**2 * (B - FEm), 15), "-(pi/6) int g^2": mp.nstr(pred, 15),
                   "residual": mp.nstr(L**2 * (B - FEm) - pred, 3)})
        if L >= 20:
            okc &= abs(L**2 * (B - FEm) - pred) < 1e-8
    # consistency with the (independent, numpy-grid) D18 rows at L = 20
    r20 = [r for r in rows18[name]["rows"] if r["L"] == 20.0][0]
    okc &= abs(20.0**2 * r20["(FT99-FE)/FE"] * float(FE_w) / float(pred) - 1) < 1e-3
    rows18c[name] = {"int g^2": str(I_g2), "rows": rr}
# Ford-Roman 1995 cylinder bound (9410043.tex:522-525) expanded for large L (Lorentzian f, int g^2 = int f = 1)
tau0, Lb2 = sp.symbols("tau0 L", positive=True)
fr = sp.pi / Lb2**2 / (sp.cosh(4 * sp.pi * tau0 / Lb2) - 1)
sS = sp.Symbol("s", positive=True)                                                # s = 1/L
ser = sp.series(fr.subs(Lb2, 1 / sS), sS, 0, 4).removeO()
okc &= sp.simplify(ser - (1 / (8 * sp.pi * tau0**2) - sp.pi / 6 * sS**2)) == 0
rows18c["FR95 cylinder bound, large L"] = str(ser)
# Same window as E8 / D14 (gA, L = 10; gA changes sign, so this is the mode-sum formula with g in place of
# f^{1/2}, i.e. 2 int boxC with N = inf): it equals FE - (pi/6L^2) int g^2 AND the 40-mode c-number that
# comprobaciones/diseno_m1m2.json uses as "proven_bound" next to the Bogoliubov infimum.  Hence, with ONE window:
# true minimum / full mode-sum bound / Lean bound = -0.0542 / -0.0865 / -0.1595.
ghA = sp.integrate(gA_s * sp.exp(-sp.I * wS * tS), (tS, -sp.oo, sp.oo), conds="none")
ghA2 = sp.lambdify(wS, sp.simplify(sp.expand_complex(ghA * sp.conjugate(ghA))), "mpmath")
LA = 10
BA = (1 / mp.pi) * 2 * mp.fsum((2 * mp.pi * n / LA) / (2 * LA) * mp.quad(ghA2, [2 * mp.pi * n / LA, 2 * mp.pi * n / LA + 4, mp.inf])
                               for n in range(1, int(16 * LA / (2 * mp.pi)) + 2))
predA = mp.mpf(FE1) - mp.pi / (6 * LA**2) * mp.mpf(sp.N(sp.integrate(gA_s**2, (tS, -sp.oo, sp.oo)), 40))
bogA = dj["values"]["exact infimum >= proven bound, box L=10, 40 modes (gA)"]
okc &= abs(BA - predA) < 1e-9 and abs(float(BA) + bogA["proven_bound"]) < 1e-9
rows18c["gA, L=10 (same window as E8/D14)"] = {
    "full mode-sum bound": mp.nstr(BA, 12), "FE - (pi/6L^2) int g^2": mp.nstr(predA, 12),
    "diseno_m1m2 40-mode c-number": bogA["proven_bound"], "Bogoliubov infimum": bogA["inf_over_states"],
    "Lean bound": float(lean_bound_L10),
    "infimum / full mode-sum bound": round(bogA["inf_over_states"] / -float(BA), 4),
    "infimum / Lean bound": round(bogA["inf_over_states"] / float(lean_bound_L10), 4),
    "full mode-sum bound / Lean bound": round(-float(BA) / float(lean_bound_L10), 4)}
chk("D18c Casimir: 2 int boxC(N=inf) - FE = -(pi/6L^2) int g^2 + o(1/L^2) (gG, gP; mpmath 30 digits, "
    "residual < 1e-8 at L = 20, 40; gA L=10 = 40-mode c-number of E8; FR95 cylinder bound = 1/(8 pi tau0^2) - pi/(6L^2) + O(L^-4))",
    okc, rows18c)
values["D18c Casimir correction"] = rows18c

# D19 box_all_modes_sqz: with MORE modes (n = +-1, +-2) the squeezed state of n = +1 has the same E.
# Sum the FULL two-point matrices (j != k included), computed from Fock matrices, so that the
# check can fail where sqz_pair_offdiag matters.  Occupation cut 4 per mode (the state lives in occupation <= 2
# of n = +1; X psi reaches 3), 4 modes -> dimension 256.
#   :X_Q(t)^2: = sum_{j,k} [ p_j p_k e^{-i(w_j+w_k)t} a_j a_k + conj(p_j) p_k e^{i(w_j-w_k)t} a_j^dag a_k
#                           + p_j conj(p_k) e^{-i(w_j-w_k)t} a_k^dag a_j + conj(p_j p_k) e^{i(w_j+w_k)t} a_j^dag a_k^dag ]
# Independent pointwise cross-check (no normal-ordering formula): <:X^2:>_psi = <psi|X^2|psi> - <0|X^2|0>.
NM19 = 4
a19 = np.diag(np.sqrt(np.arange(1, NM19)), 1).astype(complex)
I19 = np.eye(NM19)
def op_at(i, nmodes):
    out = np.array([[1.0 + 0j]])
    for j in range(nmodes):
        out = np.kron(out, a19 if j == i else I19)
    return out
modes19 = (1, -1, 2, -2)
ops19 = {n: op_at(i, 4) for i, n in enumerate(modes19)}
vac19 = np.zeros(NM19 ** 4, complex)
vac19[0] = 1.0
def amp19(n):   # (p_t, p_x) of mode n and its angular frequency
    wn_ = 2 * np.pi * abs(n) / L17
    kn_ = 2 * np.pi * n / L17
    return wn_, ((-1j * wn_) / np.sqrt(2) / np.sqrt(2 * L17 * wn_), (1j * kn_) / np.sqrt(2) / np.sqrt(2 * L17 * wn_))
def twopt(psi_):  # full matrices over modes19
    m = len(modes19)
    AA, AdA, AdAd = (np.zeros((m, m), complex) for _ in range(3))
    for i, ni in enumerate(modes19):
        for j, nj in enumerate(modes19):
            ai, aj = ops19[ni], ops19[nj]
            AA[i, j] = np.vdot(psi_, ai @ aj @ psi_)
            AdA[i, j] = np.vdot(psi_, ai.conj().T @ aj @ psi_)
            AdAd[i, j] = np.vdot(psi_, ai.conj().T @ aj.conj().T @ psi_)
    return AA, AdA, AdAd
def nordX2(tp, idx, t, diag_only=False):
    """<:sum_Q X_Q(t)^2:> from the two-point matrices, modes modes19[idx] (array in t)"""
    AA, AdA, AdAd = tp
    out = np.zeros_like(np.atleast_1d(t), dtype=complex)
    for q in (0, 1):
        for j in idx:
            for k in idx:
                if diag_only and j != k:
                    continue
                wj, pj = amp19(modes19[j]); wk, pk = amp19(modes19[k])
                pj, pk = pj[q], pk[q]
                out += (pj * pk * np.exp(-1j * (wj + wk) * t) * AA[j, k]
                        + np.conj(pj) * pk * np.exp(1j * (wj - wk) * t) * AdA[j, k]
                        + pj * np.conj(pk) * np.exp(-1j * (wj - wk) * t) * AdA[k, j]
                        + np.conj(pj * pk) * np.exp(1j * (wj + wk) * t) * AdAd[j, k])
    return out
def X2_direct(psi_, idx, t):
    """<psi|sum_Q X_Q(t)^2|psi> - <0|sum_Q X_Q(t)^2|0>, explicit field operator, no normal ordering"""
    tot = 0j
    for q in (0, 1):
        X = sum(amp19(modes19[j])[1][q] * np.exp(-1j * amp19(modes19[j])[0] * t) * ops19[modes19[j]]
                + np.conj(amp19(modes19[j])[1][q]) * np.exp(1j * amp19(modes19[j])[0] * t) * ops19[modes19[j]].conj().T
                for j in idx)
        tot += np.vdot(psi_, X @ X @ psi_) - np.vdot(vac19, X @ X @ vac19)
    return tot
psi19 = vac19.copy()
psi19[2 * NM19 ** 3] = c17 * np.sqrt(2)                   # |2_{+1}, 0, 0, 0>
psi19 /= np.sqrt(r17)
tp19 = twopt(psi19)
offdiag19 = max(np.abs(M_ - np.diag(np.diag(M_))).max() for M_ in tp19)
E19, pt19 = {}, 0.0
for Nc in (1, 2):
    idx = list(range(2 * Nc))
    E19[Nc] = simpson(gA_n(TT) ** 2 * nordX2(tp19, idx, TT), TT)
    for t_ in (-1.3, 0.0, 0.7, 2.9):
        pt19 = max(pt19, abs(nordX2(tp19, idx, t_)[0] - X2_direct(psi19, idx, t_)))
# control: two-mode state (|0> + c |1_{+1} 1_{+2}>)/norm has <a_{+1} a_{+2}> != 0; dropping j != k changes E.
# (A pair n, -n would NOT do: at x = 0 its coefficient p_t p_t' + p_x p_x' = (k^2 - w^2)/(4Lw) = 0, i.e. a
#  right mover and a left mover do not interfere in T00 = (T++ + T--)/2; the pair +1, +2 is right/right.)
psiC = vac19.copy()
psiC[1 * NM19 ** 3 + 1 * NM19] = 0.4 - 0.3j                  # |1_{+1}, 0_{-1}, 1_{+2}, 0_{-2}>
psiC /= np.linalg.norm(psiC)
tpC = twopt(psiC)
EC_full = simpson(gA_n(TT) ** 2 * nordX2(tpC, [0, 1, 2, 3], TT), TT)
EC_diag = simpson(gA_n(TT) ** 2 * nordX2(tpC, [0, 1, 2, 3], TT, diag_only=True), TT)
ptC = max(abs(nordX2(tpC, [0, 1, 2, 3], t_)[0] - X2_direct(psiC, [0, 1, 2, 3], t_)) for t_ in (-1.3, 0.0, 0.7, 2.9))
ok19 = (abs(E19[1] - E19[2]) < 1e-14 and abs(E19[2] - closed) < 1e-10 and offdiag19 < 1e-15
        and pt19 < 1e-13 and ptC < 1e-13 and abs(EC_full - EC_diag) > 1e-3 * abs(EC_full))
chk("D19 box_all_modes_sqz: squeezed state of n=+1 in a 4-mode Fock model (n = +-1, +-2), FULL two-point matrices "
    "(j != k included): off-diagonal entries 0, E_1 = E_2 = closed form; pointwise = <psi|X^2|psi> - <0|X^2|0>; "
    "control state where j != k changes E", ok19,
    f"E_1 = {E19[1].real:.6e}, E_2 = {E19[2].real:.6e}, closed {closed.real:.6e}, max|offdiag| {offdiag19:.1e}, "
    f"pointwise {pt19:.1e}; control E full {EC_full.real:.6e} vs diagonal-only {EC_diag.real:.6e}")

# ================================================================== EXTENSION E1 (QEI_CFT, QEI_Schwarz)
# Independent re-derivations: Fock matrices with the pointwise anchor <psi|X^2|psi> - <0|X^2|0> (no normal-ordering
# formula, no Lean mode sums), SymPy for the Schwarzian, mpmath (30 digits) quadrature for the FH regularisation with
# an EXPLICIT bump exp(1 - 1/(1-v^2)) (Lean's bump is abstract: Mathlib's exists_contDiff_tsupport_subset).
import mpmath as mp
mp.mp.dps = 30
LK = L17                                   # same box and window as D17/D19 (gA, L = 10)
wK = 2 * np.pi / LK
F2p, F2m, G0 = complex(FgA2_n(2 / LK)), complex(FgA2_n(-2 / LK)), complex(FgA2_n(0.0))
NMK = 4                                    # occupation cut per mode; 4 modes: (b1,+1), (b1,-1), (b2,+1), (b2,-1)
opsK = [op_at(i, 4) for i in range(4)]
vacK = np.zeros(NMK ** 4, complex)
vacK[0] = 1.0
def pt_px(n):                               # (p_t, p_x) of mode n (same convention as boxP), omega = 2 pi |n| / L
    wn_, kn_ = 2 * np.pi * abs(n) / LK, 2 * np.pi * n / LK
    return (-1j * wn_) / np.sqrt(2) / np.sqrt(2 * LK * wn_), (1j * kn_) / np.sqrt(2) / np.sqrt(2 * LK * wn_)
def E_of(psi_, comps):
    """int gA^2 (<psi|X^2|psi> - <0|X^2|0>) dt for X = sum_i (p_i e^{-i w t} a_i + h.c.), all modes |n| = 1 (one
    frequency w): X^2 = A^2 e^{-2iwt} + (A A^+ + A^+ A) + A^+2 e^{2iwt}; int gA^2 e^{-2iwt} = F(g^2)(2/L).
    comps = list of components, each a list of (operator index, amplitude)."""
    tot = 0j
    for comp in comps:
        A_ = sum(pq * opsK[i] for i, pq in comp)
        Ad_ = A_.conj().T
        d = lambda O: np.vdot(psi_, O @ psi_) - np.vdot(vacK, O @ vacK)
        tot += d(A_ @ A_) * F2p + d(A_ @ Ad_ + Ad_ @ A_) * G0 + d(Ad_ @ Ad_) * F2m
    return tot
modesK = ((0, 1), (0, -1), (1, 1), (1, -1))          # (boson, n) of operator index i
def comps_T00(bosons):                               # block amplitudes: components (b, q), q in {t, x}
    return [[(i, pt_px(n)[q]) for i, (b, n) in enumerate(modesK) if b == b0] for b0 in bosons for q in (0, 1)]
def comps_Tuu(bosons):                               # null component X_u = (X_t - X_x)/sqrt2, per boson
    return [[(i, (pt_px(n)[0] - pt_px(n)[1]) / np.sqrt(2)) for i, (b, n) in enumerate(modesK) if b == b0]
            for b0 in bosons]
def comps_shared():                                  # the WRONG encoding (X7): X_q = X_q^(1) + X_q^(2)
    return [[(i, pt_px(n)[q]) for i, (b, n) in enumerate(modesK)] for q in (0, 1)]
# states: squeezed (b1, +1) [witness of boxEnergyK_sqz / nullEnergyK_sqz]; control with cross-boson correlation
psiS = vacK.copy(); psiS[2 * NMK ** 3] = c17 * np.sqrt(2); psiS /= np.sqrt(r17)
psiX = vacK.copy(); psiX[1 * NMK ** 3 + 1 * NMK] = 0.7 - 0.2j; psiX /= np.linalg.norm(psiX)   # |1_(b1,+1) 1_(b2,+1)>
boundK = lambda K: -K * (FE1 + 2 * np.pi / LK * mom1)
boundKu = lambda K: -K * (FE1 / 2 + np.pi / LK * mom1)
# E1-1 additivity (energy_multi_eq_sum / boxEnergyK_eq_sum) and the X7 control
EsB = E_of(psiS, comps_T00([0, 1])); EsB1 = E_of(psiS, comps_T00([0])); EsB2 = E_of(psiS, comps_T00([1]))
ExB = E_of(psiX, comps_T00([0, 1])); ExB1 = E_of(psiX, comps_T00([0])); ExB2 = E_of(psiX, comps_T00([1]))
ExS = E_of(psiX, comps_shared())
ok1 = (abs(EsB - (EsB1 + EsB2)) < 1e-15 and abs(ExB - (ExB1 + ExB2)) < 1e-15 and abs(ExS - ExB) > 1e-3 * abs(ExB)
       and abs(EsB - closed) < 1e-12 and abs(EsB2) < 1e-15)
chk("E1-1 boxEnergyK_eq_sum, boxEnergyK_sqz (K = 2, Fock matrices, pointwise anchor): E = E^(1) + E^(2); one boson "
    "squeezed: E = closed form of D17, other block 0; control: shared amplitudes (X7) give another energy", ok1,
    f"E_sqz = {EsB.real:.6e} vs closed {closed.real:.6e}; control: block {ExB.real:.6e}, shared {ExS.real:.6e}")
# E1-2 the Lean mode-sum formula (multiP, multiNu, twoPt with ALL cross-boson entries) = the pointwise anchor
def lean_formula(psi_, comps):
    tot = 0j
    for comp in comps:
        for (i, p_i) in comp:
            for (j, p_j) in comp:
                ai, aj = opsK[i], opsK[j]
                ev_ = lambda O: np.vdot(psi_, O @ psi_)
                # amp*amp*F(g^2)(-(f1+f2))*twoPt over (s1, s2): f = -nu (a), +nu (a^dagger)
                tot += p_i * p_j * F2p * ev_(ai @ aj)
                tot += p_i * np.conj(p_j) * G0 * ev_(aj.conj().T @ ai)
                tot += np.conj(p_i) * p_j * G0 * ev_(ai.conj().T @ aj)
                tot += np.conj(p_i) * np.conj(p_j) * F2m * ev_(ai.conj().T @ aj.conj().T)
    return tot
err2 = max(abs(lean_formula(ps, comps_T00([0, 1])) - E_of(ps, comps_T00([0, 1]))) for ps in (psiS, psiX))
err2 = max(err2, max(abs(lean_formula(ps, comps_Tuu([0, 1])) - E_of(ps, comps_Tuu([0, 1]))) for ps in (psiS, psiX)))
chk("E1-2 energy_eq_sum with block amplitudes (all cross-boson two-point entries) = pointwise anchor, T00 and T_uu",
    err2 < 1e-14, f"max err {err2:.1e}")
# E1-3 chiral amplitude (chiralP_left/right/weight) and null c-number = boxC/2 (chiral_cnumber_eq)
okc3 = True
for n in (1, 2, 5, -1, -3):
    pu = (pt_px(n)[0] - pt_px(n)[1]) / np.sqrt(2)
    wn_ = 2 * np.pi * abs(n) / LK
    want = -1j * wn_ / np.sqrt(2 * LK * wn_) if n > 0 else 0
    okc3 &= abs(pu - want) < 1e-15 and abs(abs(pu) ** 2 - (np.pi * abs(n) / LK ** 2 if n > 0 else 0)) < 1e-15
totc = 0.0
for m_ in range(N9):
    for sgn in (1, -1):
        n = sgn * (m_ + 1)
        wn_, kn_ = 2 * np.pi * abs(n) / L9, 2 * np.pi * n / L9
        pu = ((-1j * wn_) - (1j * kn_)) / 2 / np.sqrt(2 * L9 * wn_)
        totc += np.abs(np.conj(pu) * FgA_n(-abs(n) / L9 - xs9)) ** 2
okc3 &= np.allclose(totc, boxC(xs9, L9, N9) / 2, rtol=1e-12, atol=0)
chk("E1-3 chiralP: p_u = (p_t - p_x)/sqrt2 = -i w (2Lw)^{-1/2} on right movers, 0 on left movers, |p_u|^2 = pi|n|/L^2; "
    "null c-number = boxC/2 (L=3, N=7, gA)", okc3)
# E1-4 null energy of the squeezed right mover = T00 energy (null_energy_sqz_single), and the K bounds
EsU = E_of(psiS, comps_Tuu([0, 1])); ExU = E_of(psiX, comps_Tuu([0, 1]))
ok4 = (abs(EsU - closed) < 1e-12 and EsU.real < 0 and EsB.real < 0
       and min(EsB.real, ExB.real) >= boundK(2) and min(EsU.real, ExU.real) >= boundKu(2))
chk("E1-4 nullEnergyK_sqz = sqzEnergy < 0; qei_box_1p1_K and qei_null_box_1p1_K (K = 2) respected by both states",
    ok4, f"E_u(sqz) = {EsU.real:.6e}; bounds K=2: T00 {boundK(2):.6f}, T_uu {boundKu(2):.6f}; control E_u {ExU.real:.6e}")
# E1-5 constants in Mathlib's Fourier convention (fh_const_fourier, fe_chiral_const_fourier)
xi2 = trap(XI ** 2 * np.abs(FgA_n(XI)) ** 2, XI)
Id1 = float(I_d1)
ok5 = abs(Id1 / (12 * np.pi) - np.pi / 3 * xi2) < 1e-12 and abs(Id1 / (8 * np.pi) - np.pi / 2 * xi2) < 1e-12
chk("E1-5 (1/12pi) int g'^2 = (pi/3) int xi^2|Fg|^2 and (1/8pi) int g'^2 = (pi/2) int xi^2|Fg|^2 (gA)", ok5,
    f"{Id1 / (12 * np.pi):.12f} vs {np.pi / 3 * xi2:.12f}")
# E1-6 Schwarzian (SymPy, generic k): V' = k^{-2} => {V,v} = -2 k''/k ; and k^2 {V} = -2 k k''
vS = sp.Symbol("v", real=True)
kf = sp.Function("k")(vS)
V1 = kf ** -2
V2, V3 = sp.diff(V1, vS), sp.diff(V1, vS, 2)
schw = sp.simplify(V3 / V1 - sp.Rational(3, 2) * (V2 / V1) ** 2 + 2 * sp.diff(kf, vS, 2) / kf)
chk("E1-6 schwarzian_reparam (SymPy, generic k > 0): {V,v} + 2k''/k = 0 for V' = k^{-2}", schw == 0, str(schw))
# E1-7 FH regularisation, variant X6b, with an explicit bump (mpmath): splice, k^2 = g^2 + eps - eps eta(.-n),
#      derivative bound, D_eps <= |supp g|, and int k'^2 -> int g'^2
bS = sp.exp(1 - 1 / (1 - vS ** 2))
b_ = sp.lambdify(vS, bS, "mpmath"); b1_ = sp.lambdify(vS, sp.diff(bS, vS), "mpmath")
b2_ = sp.lambdify(vS, sp.diff(bS, vS, 2), "mpmath")
beta = lambda v: b_(v) if abs(v) < 1 else mp.mpf(0)
beta1 = lambda v: b1_(v) if abs(v) < 1 else mp.mpf(0)
beta2 = lambda v: b2_(v) if abs(v) < 1 else mp.mpf(0)
Ib = mp.quad(beta, [-1, 0, 1])
rho = lambda v: beta(v) / Ib
rho1 = lambda v: beta1(v) / Ib
nsh = 4
Ig1 = mp.quad(lambda v: beta1(v) ** 2, [-1, 0, 1])
Irho1 = mp.quad(lambda v: rho1(v) ** 2, [-1, 0, 1])
rows7, ok7 = [], True
for eps in (mp.mpf("0.1"), mp.mpf("0.01"), mp.mpf("0.001")):
    Dd = mp.quad(lambda v: beta(v) ** 2 / (beta(v) ** 2 + eps), [-1, 0, 1])
    W = lambda v: 1 / (beta(v) ** 2 + eps) + Dd / eps * rho(v - nsh)
    W1 = lambda v: -2 * beta(v) * beta1(v) / (beta(v) ** 2 + eps) ** 2 + Dd / eps * rho1(v - nsh)
    kk = lambda v: 1 / mp.sqrt(W(v))
    k1 = lambda v: -W1(v) / (2 * W(v) ** mp.mpf(1.5))
    splice = mp.quad(lambda v: W(v) - 1 / eps, [-1, 0, 1, nsh - 1, nsh, nsh + 1])
    eta = lambda v: Dd * rho(v) / (1 + Dd * rho(v))
    pts = [mp.mpf(x) for x in ("-0.9", "-0.3", "0", "0.55", "3.2", "4", "4.7", "7")]
    form = max(abs(kk(v) ** 2 - (beta(v) ** 2 + eps - eps * eta(v - nsh))) for v in pts)
    ptb = max(k1(v) ** 2 - (beta1(v) ** 2 + eps * Dd ** 2 / 4 * rho1(v - nsh) ** 2) for v in pts + [mp.mpf("0.97"),
              mp.mpf("4.98")])
    Ik1 = mp.quad(lambda v: k1(v) ** 2, [-1, 0, 1, nsh - 1, nsh, nsh + 1])
    ok7 &= (abs(splice) < mp.mpf(10) ** -20 and form < mp.mpf(10) ** -25 and ptb <= 0 and Dd <= 2
            and Ik1 <= Ig1 + eps * Dd ** 2 / 4 * Irho1)
    rows7.append([float(eps), float(splice), float(Ik1), float(Ig1 + eps * Dd ** 2 / 4 * Irho1), float(Dd)])
ok7 &= abs(rows7[-1][2] - float(Ig1)) < 0.05 * float(Ig1)
chk("E1-7 regK (FH Lemma 4.2, variant X6b; EXPLICIT plateau exp(1-1/(1-v^2)), n = 4 -- Lean's `bump` is "
    "exists_bump.choose (not computable): this checks the construction, not the Lean object): splice int(W - 1/eps) = 0, "
    "k^2 = g^2 + eps - eps eta(.-n), k'^2 <= g'^2 + (eps D^2/4) rho'^2 pointwise, D <= |supp g| = 2, "
    "int k'^2 <= int g'^2 + (eps D^2/4) int rho'^2 and -> int g'^2",
    ok7, {"[eps, splice, int k'^2, bound, D_eps]": rows7, "int g'^2": float(Ig1)})
# E1-8 coherent witness with phi = 1 + beta (the X4 witness of ext round 1; REMOVED from Lean in ext-r1 because
#      phi = 1 + beta is NOT admissible, see E1-10) and the ground-state identity of CFTQEIHyp.coherent (still used)
I8a = mp.quad(lambda v: beta(v) ** 2 * beta2(v) / (1 + beta(v)), [-1, 0, 1])
I8b = -mp.quad(lambda v: beta1(v) ** 2 * beta(v) * (2 + beta(v)) / (1 + beta(v)) ** 2, [-1, 0, 1])
kg = lambda v: 1 + mp.mpf("0.5") * beta(2 * (v - mp.mpf("0.3")))          # k' of compact support (any k works)
kg1 = lambda v: mp.mpf("1.0") * beta1(2 * (v - mp.mpf("0.3")))
phi_ = lambda v: 1 + beta(v)
gsl = mp.quad(lambda v: kg1(v) ** 2 + kg(v) ** 2 * beta2(v) / phi_(v), [-1, -0.2, 0, 0.3, 0.8, 1])
gsr = mp.quad(lambda v: (kg1(v) - kg(v) * beta1(v) / phi_(v)) ** 2, [-1, -0.2, 0, 0.3, 0.8, 1])
ok8 = (abs(I8a - I8b) < mp.mpf(10) ** -20 and I8a < 0 and I8a >= -Ig1 and abs(gsl - gsr) < mp.mpf(10) ** -20
       and gsr >= 0)
chk("E1-8 (former X4 witness phi = 1 + b, not admissible, removed from Lean) int b^2 b''/(1+b) = "
    "-int b'^2 b(2+b)/(1+b)^2 < 0 and >= -int b'^2 (qei_fh_window holds, "
    "E < 0); ground-state identity int k'^2 + int k^2 phi''/phi = int (k' - k phi'/phi)^2 >= 0", ok8,
    {"int b^2 b''/(1+b)": float(I8a), "-int b'^2": float(-Ig1), "ground state": float(gsr)})
# E1-9 the bound is attained inside the interface (qei_fh_attained) and k = regK(bump, 1, 4) is not constant
Dd1 = mp.quad(lambda v: beta(v) ** 2 / (beta(v) ** 2 + 1), [-1, 0, 1])
W9 = lambda v: 1 / (beta(v) ** 2 + 1) + Dd1 * rho(v - nsh)
kk9 = lambda v: 1 / mp.sqrt(W9(v))
k9_1 = lambda v: mp.diff(kk9, v)
k9_2 = lambda v: mp.diff(kk9, v, 2)
seg = [-1, -0.5, 0, 0.5, 1, nsh - 1, nsh - 0.5, nsh, nsh + 0.5, nsh + 1]
mp.mp.dps = 20
att = mp.quad(lambda v: kk9(v) * k9_2(v), seg) + mp.quad(lambda v: k9_1(v) ** 2, seg)
mp.mp.dps = 30
ok9 = abs(att) < mp.mpf(10) ** -8 and abs(kk9(0) ** 2 - 2) < mp.mpf(10) ** -25 and abs(kk9(10) ** 2 - 1) < mp.mpf(10) ** -25
chk("E1-9 qei_fh_attained / exists_admissible_nonconst: int k k'' + int k'^2 = 0 for k = regK(bump, 1, 4) "
    "(EXPLICIT plateau, not Lean's `bump := exists_bump.choose`); k(0)^2 = 2, k(10)^2 = 1", ok9,
    f"int k k'' + int k'^2 = {float(att):.1e}")
# ---- independent numerics for the regularised windows (E1b)
# E1-10 phi = 1 + beta is NOT admissible (splice integral != 0), and the NEW witness exists_cft_interface_neg:
#       phi = k = regK(plateau, 1, 4) admissible, g = chi k with chi a smooth step = 1 on [-2, 6] (supp k' in [-1, 5]),
#       E(g^2) = (1/12pi) int g^2 k''/k over the WHOLE support of g = -(1/12pi) int k'^2 < 0 (c = 1)
spl_bad = mp.quad(lambda v: (1 + beta(v)) ** -2 - 1, [-1, 0, 1])
fS = lambda x: mp.e ** (-1 / x) if x > 0 else mp.mpf(0)
sstep = lambda x: fS(x) / (fS(x) + fS(1 - x))
chi = lambda v: sstep(v + 3) * sstep(7 - v)
mp.mp.dps = 20
seg10 = [-3, -2, -1, -0.5, 0, 0.5, 1, 2, nsh - 1, nsh - 0.5, nsh, nsh + 0.5, nsh + 1, 6, 7]
Eg = mp.quad(lambda v: (chi(v) * kk9(v)) ** 2 * k9_2(v) / kk9(v), seg10) / (12 * mp.pi)
Ek1 = mp.quad(lambda v: k9_1(v) ** 2, seg) / (12 * mp.pi)
spl_k = mp.quad(lambda v: W9(v) - 1, [-1, 0, 1, nsh - 1, nsh, nsh + 1])
mp.mp.dps = 30
ok10 = spl_bad < -mp.mpf("0.1") and abs(spl_k) < mp.mpf(10) ** -15 and Eg < 0 and abs(Eg + Ek1) < mp.mpf(10) ** -8
chk("E1-10 phi = 1 + b is NOT admissible: int((1+b)^-2 - 1) < 0; k = regK(plateau, 1, 4) IS "
    "(splice 0); exists_cft_interface_neg: E(g^2) = (1/12pi) int (chi k)^2 k''/k = -(1/12pi) int k'^2 < 0 (c = 1, "
    "chi explicit smooth step = 1 on [-2, 6])", ok10,
    {"int((1+b)^-2 - 1)": float(spl_bad), "splice of k": float(spl_k), "E(g^2)": float(Eg),
     "-(1/12pi) int k'^2": float(-Ek1)})
# E1-11 the counterexample and the two theorems that replace H_lineal / H_decay on all windows:
#   T = (1+v^2)^-1 in L^1 with int T = pi; F = 1 + v^2: int_{-R}^{R} F T = 2R (not integrable -> Bochner 0);
#   G = -(1+v^2) + 1: int_{-R}^{R} G T = -2R + 2 atan R (not integrable -> 0); F + G = 1: int T = pi != 0 + 0.
#   physE_decay: int beta(v - n) T(v) dv -> 0, ~ (int beta)/n^2.
intT = mp.quad(lambda v: 1 / (1 + v ** 2), [-mp.inf, 0, mp.inf])
partF = [float(mp.quad(lambda v: 1, [-R, R])) for R in (10, 100, 1000)]
partG = [float(mp.quad(lambda v: (-(1 + v ** 2) + 1) / (1 + v ** 2), [-R, 0, R])) for R in (10, 100, 1000)]
dec = [mp.quad(lambda v: beta(v - n) / (1 + v ** 2), [n - 1, n, n + 1]) for n in (10, 100, 1000)]
ok11 = (abs(intT - mp.pi) < mp.mpf(10) ** -25 and partF == [20.0, 200.0, 2000.0]
        and all(abs(partG[i] - (-2 * R + 2 * float(mp.atan(R)))) < 1e-9 for i, R in enumerate((10, 100, 1000)))
        and dec[0] > dec[1] > dec[2] > 0 and abs(dec[2] * 1000 ** 2 / Ib - 1) < 1e-2)
chk("E1-11 physE_not_lineal_all: int (1+v^2)^-1 = pi, int_{-R}^{R} F T = 2R and G T = -2R + 2atan R "
    "diverge (Bochner gives 0 + 0 != pi); physE_decay: int b(v-n)/(1+v^2) -> 0 like (int b)/n^2", ok11,
    {"int T": float(intT), "partial F T (R=10,100,1000)": partF, "partial G T": partG,
     "decay n=10,100,1000": [float(d) for d in dec]})
# E1-12 gap between the Fewster-Eveson-type constant and FH (qei_fh_gap_fe): (1/8pi)/(1/12pi) = 3/2 exactly,
#   and on the window gA: -(1/8pi) int g'^2 < -(1/12pi) int g'^2 (numbers from the same int g'^2 as E1-5)
ratio = sp.nsimplify((1 / (8 * sp.pi)) / (1 / (12 * sp.pi)))
fe8, fh12 = float(I_d1 / (8 * sp.pi)), float(I_d1 / (12 * sp.pi))
chk("E1-12 qei_fh_gap_fe: (1/8pi)/(1/12pi) = 3/2 (SymPy) and -(1/8pi) int gA'^2 < -(1/12pi) int gA'^2: "
    "the nullSharp value is below FH's sharp infimum", ratio == sp.Rational(3, 2) and -fe8 < -fh12,
    {"ratio": str(ratio), "-(1/8pi) int g'^2": -fe8, "-(1/12pi) int g'^2": -fh12})

# ---- the normalisation c = 1 and the CFT density
# E1-13 the base's T_uu has central charge c = 1 in FH's convention (bridge between nullSharp, -1/8pi, and
#   qei_fh_gap_fe at c = 1).  Independent of Lean: (i) the null weight |p_u|^2 = pi n / L^2 is READ from the statement
#   of `null_weight` in QEI_Null.lean; with omega = 2 pi n / L the continuum limit sum_n -> (L/2pi) int dk gives the
#   weight k/(4pi), and int_0^oo k/(4pi) e^{-ik(D - i eps)} dk = -1/(4pi (D - i eps)^2) (vacuum two-point function of
#   X_u); (ii) point splitting in the reparametrised vacuum, V'(u)V'(u')/(V(u)-V(u'))^2 - 1/(u-u')^2 -> {V,u}/6 (generic
#   Taylor coefficients); (iii) hence <T_uu> = -(1/4pi){V,u}/6 = -(1/24pi){V,u}, which is FH's law -(c/24pi){V,u}
#   (FH:527-531; Lean's H_transform uses c/(24pi)) with c = 1.
nw_src = (HERE / "QEI_Null.lean").read_text()
nw_ok = "else π * ((i.1 : ℝ) + 1) / L ^ 2" in nw_src
kq, Lq, nq, epsq = sp.symbols('k L n epsilon', positive=True)
Dq = sp.symbols('D', real=True)
w13 = sp.simplify((sp.pi * nq / Lq ** 2).subs(nq, kq * Lq / (2 * sp.pi)) * Lq / (2 * sp.pi))
two_pt = sp.simplify(sp.integrate(w13 * sp.exp(-sp.I * kq * (Dq - sp.I * epsq)), (kq, 0, sp.oo), conds='none'))
two_pt_ok = sp.simplify(two_pt - (-1 / (4 * sp.pi * (Dq - sp.I * epsq) ** 2))) == 0
hq, b1q, b2q, b3q, b4q = sp.symbols('h a1 a2 a3 a4')
Vp = b1q + b2q * hq + b3q * hq ** 2 / 2 + b4q * hq ** 3 / 6           # V'(u+h)/V'(u) pieces with V'(u) = a1
dV = b1q * hq + b2q * hq ** 2 / 2 + b3q * hq ** 3 / 6 + b4q * hq ** 4 / 24
lim13 = sp.limit(b1q * Vp / dV ** 2 - 1 / hq ** 2, hq, 0)
schw = b3q / b1q - sp.Rational(3, 2) * (b2q / b1q) ** 2
split_ok = sp.simplify(lim13 - schw / 6) == 0
coef = sp.nsimplify(sp.Rational(-1, 1) / (4 * sp.pi) / 6 / (-1 / (24 * sp.pi)))   # = c
chk("E1-13 the base's T_uu has c = 1 in FH's convention: weight pi n/L^2 read from null_weight -> "
    "k/(4pi) dk; two-point -1/(4pi (D - i0)^2); point splitting -> {V,u}/6; <T_uu> = -(1/24pi){V,u} = FH with c = 1",
    nw_ok and w13 == kq / (4 * sp.pi) and two_pt_ok and split_ok and coef == 1,
    {"continuum weight": str(w13), "two-point": str(two_pt), "c": str(coef)})
# E1-14 coherentE_eq_physE / exists_cft_density_neg: the density T = (1/12pi) k''/k of the admissible k of
#   E1-9/E1-10 (c = 1) vanishes outside [-1, 5] (supp k'), is integrable (int |T| finite), and int (chi k)^2 T computed
#   as physE (product of the window with the DENSITY, a different integrand from E1-10's (1/12pi) * int (chi k)^2 k''/k)
#   equals -(1/12pi) int k'^2 < 0.  Also physE is linear on two bounded windows (g^2 and the plateau eta(. - 1/2), which overlaps supp T).
mp.mp.dps = 20
Tden = lambda v: k9_2(v) / kk9(v) / (12 * mp.pi)
outside = max(abs(Tden(v)) for v in (-3, -2, -1.5, 5.5, 6.5, 9))
intAbsT = mp.quad(lambda v: abs(Tden(v)), seg)
physEg = mp.quad(lambda v: (chi(v) * kk9(v)) ** 2 * Tden(v), seg10)
eta2 = lambda v: rho(v - mp.mpf("0.5"))
lin_lhs = mp.quad(lambda v: ((chi(v) * kk9(v)) ** 2 + mp.mpf('0.3') * eta2(v)) * Tden(v), seg10)
lin_rhs = physEg + mp.mpf('0.3') * mp.quad(lambda v: eta2(v) * Tden(v), seg10)
mp.mp.dps = 30
ok14 = (outside < mp.mpf(10) ** -12 and intAbsT < 10 and physEg < 0 and abs(physEg + Ek1) < mp.mpf(10) ** -8
        and abs(lin_lhs - lin_rhs) < mp.mpf(10) ** -10)
chk("E1-14 coherentE_eq_physE / exists_cft_density_neg: T = (1/12pi) k''/k is 0 outside supp k', "
    "int |T| < oo, physE T (g^2) = -(1/12pi) int k'^2 < 0, physE linear on bounded windows", ok14,
    {"max |T| outside [-1,5]": float(outside), "int |T|": float(intAbsT), "physE T (g^2)": float(physEg),
     "-(1/12pi) int k'^2": float(-Ek1), "linearity defect": float(abs(lin_lhs - lin_rhs))})

# ================================================================== EXTENSION E2 (QEI_Null)
# Independent re-derivations, NOT copies of the Lean proofs:
#  * the mode functions u_n(t,x) = (2Lw)^{-1/2} e^{-iwt+ikx} differentiated NUMERICALLY (mpmath) at general points;
#  * energies from the pointwise anchor <psi|X(t,x)^2|psi> - <0|X(t,x)^2|0> = ||X psi||^2 - ||X 0||^2 (X Hermitian),
#    explicit Fock matrices (4 modes n = +1, -1, +2, -2, cut 5), t-quadrature (Simpson): no normal-ordering formula,
#    no Lean mode sum;
#  * the DSNEC by 2D quadrature in (u, v), with the field evaluated at the spacetime point (t, x) = ((u+v)/2, (v-u)/2).
LN = L17                                   # same box as D17/D19/E1 (L = 10), window gA
def mode_fn(n, t, x):
    w_, k_ = 2 * mp.pi * abs(n) / LN, 2 * mp.pi * n / LN
    return mp.exp(1j * (-w_ * t + k_ * x)) / mp.sqrt(2 * LN * w_)
def pu_pv(n):                              # (X_t -+ X_x)/sqrt2 from the base amplitudes (p_t, p_x)
    pt_, px_ = pt_px(n)
    return (pt_ - px_) / np.sqrt(2), (pt_ + px_) / np.sqrt(2)
# E2-1 nullP / nullPv are the null derivatives of the modes at EVERY point; right movers depend on u, left on v
err1, okw = 0.0, True
for n in (1, 2, -1, -3):
    pu_, pv_ = pu_pv(n)
    for (t0, x0) in ((0.3, -0.7), (1.1, 0.4), (-2.5, 3.0)):
        ph = mp.exp(2j * mp.pi * (-(abs(n) / LN) * t0 + (n / LN) * x0))
        du = mp.diff(lambda s: mode_fn(n, t0 + s / 2, x0 - s / 2), 0)
        dv = mp.diff(lambda s: mode_fn(n, t0 + s / 2, x0 + s / 2), 0)
        err1 = max(err1, abs(complex(du) - pu_ * complex(ph)), abs(complex(dv) - pv_ * complex(ph)))
        shift = mode_fn(n, t0 - x0, 0) if n > 0 else mode_fn(n, t0 + x0, 0)
        err1 = max(err1, abs(complex(mode_fn(n, t0, x0) - shift)))
    w_ = np.pi * abs(n) / LN ** 2
    okw &= abs(abs(pu_) ** 2 - (w_ if n > 0 else 0)) < 1e-15 and abs(abs(pv_) ** 2 - (w_ if n < 0 else 0)) < 1e-15
chk("E2-1 boxMode_hasDerivAt_u/v, boxMode_right/left_eq, nullP_*/nullPv_*, null(V)_weight: d/ds u_n(t+s/2, x-+s/2) "
    "= p_{u,v} e^{2pi i(-nu t + kappa x)} at 3 points x 4 modes (mpmath numerical derivative); u_n(t,x) = u_n(t-+x, 0); "
    "|p_u|^2 = pi|n|/L^2 on right movers only, |p_v|^2 on left movers only", err1 < 1e-12 and okw, f"max err {err1:.1e}")
NME = 5
aE = np.diag(np.sqrt(np.arange(1, NME)), 1).astype(complex)
IE = np.eye(NME)
def opE(i):
    out = np.array([[1.0 + 0j]])
    for j in range(4):
        out = np.kron(out, aE if j == i else IE)
    return out
modesE = (1, -1, 2, -2)                   # operator index i <-> mode n
opsE = [opE(i) for i in range(4)]
vacE = np.zeros(NME ** 4, complex); vacE[0] = 1.0
TE = np.linspace(-9.0, 9.0, 3601)
def Xpsi(psi_, amps_, t_, x_):
    """rows: X(t,x) psi for X = sum_i (p_i e^{-i w_i t + i k_i x} a_i + h.c.); t_, x_ arrays of equal length."""
    out = np.zeros((len(t_), len(psi_)), complex)
    for i, n in enumerate(modesE):
        p_ = amps_[n]
        if p_ == 0:
            continue
        w_, k_ = 2 * np.pi * abs(n) / LN, 2 * np.pi * n / LN
        ph = np.exp(1j * (-w_ * t_ + k_ * x_))
        out += np.outer(p_ * ph, opsE[i] @ psi_) + np.outer(np.conj(p_ * ph), opsE[i].conj().T @ psi_)
    return out
def loc(psi_, amps_, t_, x_):              # <psi|:X^2:|psi> pointwise = ||X psi||^2 - ||X 0||^2
    return np.sum(np.abs(Xpsi(psi_, amps_, t_, x_)) ** 2, 1) - np.sum(np.abs(Xpsi(vacE, amps_, t_, x_)) ** 2, 1)
AMP_T = {n: pt_px(n)[0] for n in modesE}; AMP_X = {n: pt_px(n)[1] for n in modesE}
AMP_U = {n: pu_pv(n)[0] for n in modesE}; AMP_V = {n: pu_pv(n)[1] for n in modesE}
def E1d(psi_, amps_):                      # int g^2 <:X^2:> dt along x = 0
    return simpson(gA_n(TE) ** 2 * loc(psi_, amps_, TE, 0 * TE), TE)
def state(arr):
    v_ = arr.reshape(-1).astype(complex)
    return v_ / np.linalg.norm(v_)
rngE = np.random.default_rng(2026)
def rnd(shape):
    return rngE.normal(size=shape) + 1j * rngE.normal(size=shape)
low = np.zeros((NME,) * 4); low[:3, :3, :3, :3] = 1      # occupations <= 2: X psi stays inside the cut
psiRand = state(rnd((NME,) * 4) * low)                   # generic: right-right, left-left and right-left correlations
bnd_null = -(FE1 / 2 + np.pi / LN * mom1)
bnd_box = -(FE1 + 2 * np.pi / LN * mom1)
# E2-2 T00 = T_uu + T_vv (boxEnergy_eq_null_add) and the bounds, generic state
E00 = E1d(psiRand, AMP_T) + E1d(psiRand, AMP_X); Euu = E1d(psiRand, AMP_U); Evv = E1d(psiRand, AMP_V)
ok22 = abs(E00 - (Euu + Evv)) < 1e-12 and Euu >= bnd_null and Evv >= bnd_null and E00 >= bnd_box
chk("E2-2 boxEnergy_eq_null_add (random state, 4 modes, pointwise anchor): E00 = E_uu + E_vv; qei_null_box_1p1, "
    "qei_nullV_box_1p1 and qei_box_1p1 bounds hold", ok22,
    f"E00 {E00:.6e} = {Euu:.6e} + {Evv:.6e}; null bound {bnd_null:.6f}")
# E2-3 nullEnergy_congr_right: same right movers, different left movers -> same E_uu (E_vv changes)
R2 = rnd((3, 3)); La, Lb = rnd((3, 3)), rnd((3, 3))
def prodst(R_, L_):                        # index order (n=+1, n=-1, n=+2, n=-2)
    arr = np.zeros((NME,) * 4, complex)
    arr[:3, :3, :3, :3] = np.einsum("ac,bd->abcd", R_, L_)
    return state(arr)
psA, psB = prodst(R2, La), prodst(R2, Lb)
uA, uB, vA, vB = E1d(psA, AMP_U), E1d(psB, AMP_U), E1d(psA, AMP_V), E1d(psB, AMP_V)
chk("E2-3 nullEnergy_congr_right: psi_R x phi_L vs psi_R x phi'_L give the same E_uu, different E_vv", abs(uA - uB) < 1e-13
    and abs(vA - vB) > 1e-4, f"E_uu {uA:.6e} vs {uB:.6e}; E_vv {vA:.6e} vs {vB:.6e}")
# E2-4 (= Y1) squeezed right mover / left mover
def sqz(idx):
    arr = np.zeros((NME,) * 4, complex); arr[0, 0, 0, 0] = 1.0
    ix = [0, 0, 0, 0]; ix[idx] = 2; arr[tuple(ix)] = c17 * np.sqrt(2)
    return arr.reshape(-1) / np.sqrt(r17)
psSR, psSL = sqz(0), sqz(1)
uR, vR = E1d(psSR, AMP_U), E1d(psSR, AMP_V)
uL, vL, tL = E1d(psSL, AMP_U), E1d(psSL, AMP_V), E1d(psSL, AMP_T) + E1d(psSL, AMP_X)
ok24 = (abs(uR - closed.real) < 1e-12 and abs(vR) < 1e-14 and abs(uL) < 1e-14 and abs(vL - closed.real) < 1e-12
        and abs(tL - closed.real) < 1e-12 and uR < 0 and uR >= bnd_null)
chk("E2-4 (Y1) null_energy_sqz_eq / null_energy_neg / null_energy_left_sqz / nullV_energy_left_sqz / box_energy_left_sqz: "
    "squeezed n=+1: E_uu = sqzEnergy < 0, E_vv = 0; squeezed n=-1: E_uu = 0, E_vv = E00 = sqzEnergy", ok24,
    f"E_uu(+1) {uR:.6e}, closed {closed.real:.6e}, E_uu(-1) {uL:.1e}, E00(-1) {tL:.6e}")
# E2-5 c-numbers (null_cnumber_eq, nullV_cnumber_eq) and the half box bound (qei_half_box) for several L, N
totU = np.zeros_like(xs9); totV = np.zeros_like(xs9)
for m_ in range(N9):
    for sgn in (1, -1):
        n = sgn * (m_ + 1)
        w_, k_ = 2 * np.pi * abs(n) / L9, 2 * np.pi * n / L9
        pt_, px_ = (-1j * w_) / np.sqrt(2) / np.sqrt(2 * L9 * w_), (1j * k_) / np.sqrt(2) / np.sqrt(2 * L9 * w_)
        totU += np.abs(np.conj((pt_ - px_) / np.sqrt(2)) * FgA_n(-abs(n) / L9 - xs9)) ** 2
        totV += np.abs(np.conj((pt_ + px_) / np.sqrt(2)) * FgA_n(-abs(n) / L9 - xs9)) ** 2
ok25 = np.allclose(totU, boxC(xs9, L9, N9) / 2, rtol=1e-12, atol=0) and np.allclose(totV, totU, rtol=1e-12, atol=0)
for L in (0.5, 2.0, 10.0, 100.0):
    for N in (1, 7, int(5 * L) + 2):
        m = np.arange(1, N + 1)
        half = np.sum(2 * np.pi * m / L**2 * np.interp(m / L, Ufine, tail))      # 2 int_0^inf boxC/2
        ok25 &= half <= FE1 / 2 + np.pi / L * mom1 + 1e-12
chk("E2-5 null_cnumber_eq / nullV_cnumber_eq: sum|y_u|^2 = sum|y_v|^2 = boxC/2 (L=3, N=7); 2 int_0^inf boxC/2 <= "
    "(1/8pi) int g'^2 + (pi/L) int u|Fg|^2 (4 L x 3 N)", ok25)
# E2-6 continuum (qei_null_1p1_of_interface, QEIHyp.nullSharp): h(xi) = -vacC(|xi|)/2 integrates to -(1/8pi) int g'^2
KAP = np.linspace(0.0, 6.0, 6001)
XIp = np.linspace(0.0, 6.0, 1201)
vac = np.array([2 * np.pi * simpson(KAP * phi(KAP + x_), KAP) for x_ in XIp])
int_h = -2 * simpson(vac / 2, XIp)                       # int_R h = 2 int_0^inf h (h even)
exact8 = float(I_d1 / (8 * sp.pi))
chk("E2-6 QEIHyp.nullSharp / qei_null_1p1_of_interface: int_R -vacC(|xi|)/2 dxi = -(1/8pi) int g'^2 (gA; vacC by "
    "direct kappa-quadrature, not the Tonelli formula)", abs(int_h + exact8) < 1e-8 and int_h < 0,
    f"{int_h:.12f} vs {-exact8:.12f}")
# E2-7 (= Y3) DSNEC: 2D quadrature with the field at (t, x) = ((u+v)/2, (v-u)/2)
aW = lambda v: (1 + 0.3 * v) * np.exp(-v ** 2 / 2)          # real, not even, changes sign
UV = np.linspace(-9.0, 9.0, 601)
Ia2 = simpson(aW(UV) ** 2, UV)
rows7, ok27 = {}, True
for nm_, ps_ in (("random", psiRand), ("squeezed +1", psSR), ("squeezed -1", psSL)):
    inner = np.array([simpson(gA_n(UV) ** 2 * loc(ps_, AMP_U, (UV + v) / 2, (v - UV) / 2), UV) for v in UV])
    D = simpson(aW(UV) ** 2 * inner, UV)
    E1u = simpson(gA_n(UV) ** 2 * loc(ps_, AMP_U, UV, 0 * UV), UV)
    ok27 &= abs(D - Ia2 * E1u) < 1e-10 * max(1.0, abs(D)) and D >= Ia2 * bnd_null
    vdep = max(abs(simpson(gA_n(UV) ** 2 * loc(ps_, AMP_U, (UV + v) / 2, (v - UV) / 2), UV) - E1u) for v in (-3.0, 0.7, 4.0))
    ok27 &= vdep < 1e-12
    rows7[nm_] = [float(D), float(Ia2 * E1u), float(Ia2 * bnd_null)]
ok27 &= rows7["squeezed +1"][0] < 0 and abs(rows7["squeezed -1"][0]) < 1e-14
chk("E2-7 (Y3) dsnecEnergy_eq / dsnec_box_1p1 / exists_dsnec_state_neg / fieldFormAt_null: 2D (u,v) quadrature of "
    "a(v)^2 g(u)^2 <:T_uu(t,x):> = (int a^2) E_uu; independent of v; >= (int a^2) x null bound; < 0 for the squeezed "
    "right mover, 0 for the squeezed left mover", ok27, {"[D, (int a^2) E_uu, (int a^2) bound]": rows7})
# E2-8 nullRayEnergy_eq: the average of <:T_uu:> along the null ray v = v0 with affine parameter u
#   (field at (t, x) = ((u+v0)/2, (v0-u)/2)) equals E_uu along x = 0, for several v0 and two states
ok28, rows28 = True, {}
for nm_, ps_ in (("random", psiRand), ("squeezed +1", psSR)):
    E0 = simpson(gA_n(UV) ** 2 * loc(ps_, AMP_U, UV, 0 * UV), UV)
    rays = [float(simpson(gA_n(UV) ** 2 * loc(ps_, AMP_U, (UV + v0) / 2, (v0 - UV) / 2), UV)) for v0 in (-5.0, 0.0, 2.5, 8.0)]
    ok28 &= max(abs(r - E0) for r in rays) < 1e-12
    rows28[nm_] = [float(E0)] + rays
chk("E2-8 nullRayEnergy_eq: int g(u)^2 <:T_uu((u+v0)/2, (v0-u)/2):> du = E_uu for v0 = -5, 0, 2.5, 8 "
    "(pointwise Fock anchor, random and squeezed states)", ok28, {"[E_uu, rays v0=-5,0,2.5,8]": rows28})
# E2-9 nullRayEnergyV_eq / qei_nullRayV_box_1p1: the OTHER family of null rays.  The average of <:T_vv:> along
#   u = u0 with affine parameter v (field at (t, x) = ((u0+v)/2, (v-u0)/2), amplitudes p_v) equals E_vv along x = 0,
#   for several u0 and three states, and respects the null bound; < 0 for the squeezed LEFT mover.  Also E2-8's rays
#   (T_uu, v = v0) against the same bound (qei_nullRay_box_1p1).
ok29, rows29 = True, {}
for nm_, ps_ in (("random", psiRand), ("squeezed -1", psSL), ("squeezed +1", psSR)):
    E0 = simpson(gA_n(UV) ** 2 * loc(ps_, AMP_V, UV, 0 * UV), UV)
    rays = [float(simpson(gA_n(UV) ** 2 * loc(ps_, AMP_V, (u0 + UV) / 2, (UV - u0) / 2), UV)) for u0 in (-6.0, 0.0, 1.5, 7.0)]
    raysU = [float(simpson(gA_n(UV) ** 2 * loc(ps_, AMP_U, (UV + v0) / 2, (v0 - UV) / 2), UV)) for v0 in (-6.0, 1.5)]
    ok29 &= max(abs(r - E0) for r in rays) < 1e-12 and min(rays + raysU) >= bnd_null
    rows29[nm_] = [float(E0)] + rays
ok29 &= rows29["squeezed -1"][0] < 0 and abs(rows29["squeezed -1"][0] - closed.real) < 1e-12 and abs(rows29["squeezed +1"][0]) < 1e-14
chk("E2-9 nullRayEnergyV_eq / qei_nullRayV_box_1p1 / qei_nullRay_box_1p1: int g(v)^2 <:T_vv((u0+v)/2, (v-u0)/2):> dv "
    "= E_vv for u0 = -6, 0, 1.5, 7 (pointwise Fock anchor); every ray (both families) >= null bound; squeezed left mover: "
    "E_vv = sqzEnergy < 0, squeezed right mover: E_vv = 0", ok29,
    {"[E_vv, rays u0=-6,0,1.5,7]": rows29, "null bound": float(bnd_null)})
# E1-15 exists_cft_window_below / qei_fh_window_optimal / integral_deriv_winCutoff_scaled_sq, c = 1:
#   k = regK(plateau, 1, 4) of E1-9 (kappa = 1, k' supported in [-1, 5]), an EXPLICIT smooth cut-off C = 1 on [-1, 1],
#   0 outside (-2, 2) (Lean's winCutoff is a ContDiffBump with the same radii, not computable), g = C(./l) k.
#   Direct quadrature of g'^2 (product rule, no use of the disjoint-support identity) = int k'^2 + kappa^2 (int C'^2)/l;
#   int C(./l)'^2 = (int C'^2)/l; E(g^2) = (1/12pi) int g^2 k''/k = -(1/12pi) int k'^2 for every l; hence
#   c_eff(l) = -12 pi E(g^2) / int g'^2 -> 1 from below, and exceeds c' = 0.9, 0.99 for l large enough.
Cw = lambda x: sstep(x + 2) * sstep(2 - x)
Cw1 = lambda x: mp.diff(Cw, x) if 1 < abs(x) < 2 else mp.mpf(0)
mp.mp.dps = 20
IC1 = mp.quad(lambda x: Cw1(x) ** 2, [-2, -1.5, -1, 1, 1.5, 2])
Ak = mp.quad(lambda v: k9_1(v) ** 2, seg)
rows15, ok15 = [], True
for ell in (8, 16, 64, 256, 1024):
    gl = lambda v: Cw(v / ell) * kk9(v)
    gl1 = lambda v: Cw1(v / ell) / ell * kk9(v) + Cw(v / ell) * (k9_1(v) if -1.2 < v < 5.2 else 0)
    Ig = mp.quad(lambda v: gl1(v) ** 2, [-2 * ell, -1.5 * ell, -ell, -1, 0, 1, nsh - 1, nsh, nsh + 1, ell, 1.5 * ell, 2 * ell])
    Ichi = mp.quad(lambda v: (Cw1(v / ell) / ell) ** 2, [-2 * ell, -1.5 * ell, -ell, ell, 1.5 * ell, 2 * ell])
    Egl = mp.quad(lambda v: gl(v) ** 2 * k9_2(v) / kk9(v), seg10) / (12 * mp.pi)
    ceff = -12 * mp.pi * Egl / Ig
    ok15 &= (abs(Ig - (Ak + IC1 / ell)) < mp.mpf(10) ** -8 and abs(Ichi - IC1 / ell) < mp.mpf(10) ** -10
             and abs(Egl + Ak / (12 * mp.pi)) < mp.mpf(10) ** -8 and ceff < 1)
    rows15.append([ell, float(Ig), float(Ak + IC1 / ell), float(Egl), float(ceff)])
mp.mp.dps = 30
ok15 &= all(rows15[i][4] < rows15[i + 1][4] for i in range(len(rows15) - 1)) and rows15[-1][4] > 0.99
chk("E1-15 exists_cft_window_below / qei_fh_window_optimal: g = C(v/l) k (explicit cut-off, c = 1, kappa = 1): "
    "int g'^2 = int k'^2 + (int C'^2)/l (direct quadrature), int (C(./l)')^2 = (int C'^2)/l, E(g^2) = -(1/12pi) int k'^2 "
    "for every l, c_eff = -12pi E/int g'^2 increases to 1 (> 0.99 at l = 1024)", ok15,
    {"[l, int g'^2, int k'^2 + int C'^2/l, E(g^2), c_eff]": rows15, "int C'^2": float(IC1), "int k'^2": float(Ak)})
values["E2 numbers"] = {"null bound L=10 (gA)": float(bnd_null), "E_uu squeezed +1": float(uR),
                        "E_uu / null bound": float(uR / bnd_null), "int a^2": float(Ia2)}

# ------------------------------------------------------------------ provenance
for nm in ["QEI_M1.lean", "QEI_Fourier.lean", "QEI_M2.lean", "QEI_M3.lean", "QEI_CFT.lean", "QEI_Schwarz.lean", "QEI_Null.lean"]:
    lean = HERE / nm
    values[f"SHA256 {nm} (at check time)"] = hashlib.sha256(lean.read_bytes()).hexdigest()
out = {"checks": checks, "values": values, "all_true": all(checks.values()), "n_checks": len(checks)}
(HERE / "qei_checks.json").write_text(json.dumps(out, indent=2, ensure_ascii=False))
print(f"{sum(checks.values())}/{len(checks)} True", flush=True)
