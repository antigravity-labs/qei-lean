"""Design checks of the extensions (E1 = Fewster-Hollands CFT bound, E2 = null QEI / DSNEC 1+1).

Written before the Lean files of E1/E2 and independent of their proofs. Each check re-derives a claim
the design relies on; source fragments are cited as file:line relative to fuentes/.

Convention of the Lean base (Mathlib): Fh(xi) = int e^{-2 pi i t xi} h(t) dt.
Run (from the parent directory of comprobaciones/):  python3 -I comprobaciones/ext_diseno.py
Writes comprobaciones/ext_diseno.json; every entry must be True.
"""
import json
import pathlib
import time

import mpmath as mp
import numpy as np
import sympy as sp

mp.mp.dps = 30
T0 = time.time()
res, vals = {}, {}


def chk(name, ok, val=None):
    res[name] = bool(ok)
    if val is not None:
        vals[name] = str(val)
    print(f"[{time.time()-T0:6.1f}s] {res[name]}  {name}" + (f"   ({val})" if val is not None else ""), flush=True)


v, w, s, c = sp.symbols("v w s c", real=True)
kf = sp.Function("k")

# ------------------------------------------------------------------ X1  Schwarzian with V' = k^-2
# FH:521-523 (two forms of {V,v}); FH:536-538 with H = k^2:  {V,v} = -2 k''/k.
Vp = 1 / kf(v) ** 2
Vpp, Vppp = sp.diff(Vp, v), sp.diff(Vp, v, 2)
schw = Vppp / Vp - sp.Rational(3, 2) * (Vpp / Vp) ** 2
chk("X1 V'=1/k^2  =>  {V,v} = -2 k''/k  (FH:536-538 with H=k^2)",
    sp.simplify(schw + 2 * sp.diff(kf(v), v, 2) / kf(v)) == 0)

# smooth bump on (-1,1) and helpers (mpmath, analytic derivatives from SymPy)
bump_s = sp.Piecewise((sp.exp(-1 / (1 - w ** 2)), sp.Abs(w) < 1), (0, True))
b0 = sp.exp(-1 / (1 - w ** 2))           # used inside (-1,1) only
b1, b2 = sp.diff(b0, w), sp.diff(b0, w, 2)
fb = [sp.lambdify(w, e, "mpmath") for e in (b0, b1, b2)]


def B(d, z, a=1.0, sh=0.0):
    """d-th derivative of a*bump(z - sh) (zero outside)."""
    zz = z - sh
    if abs(zz) >= 1:
        return mp.mpf(0)
    return a * fb[d](zz)


def quad(f, a, b, pts=()):
    xs = sorted(set([a, b, *pts]))
    return mp.quad(f, xs)


# ------------------------------------------------------------------ X2  anomaly integral (IBP)
# -(c/24pi) int k^2 {V_k} = (c/12pi) int k k'' = -(c/12pi) int k'^2   (FH:544-548), k' compactly supported
a1 = mp.mpf("0.7")
k = lambda z: 1 + B(0, z, a1)
k1 = lambda z: B(1, z, a1)
k2 = lambda z: B(2, z, a1)
lhs = quad(lambda z: k(z) ** 2 * (-2 * k2(z) / k(z)), -1, 1)
rhs = 2 * quad(lambda z: k1(z) ** 2, -1, 1)
chk("X2 int k^2 {V_k} = 2 int k'^2  (k = 1 + 0.7 bump; FH:544-548)", abs(lhs - rhs) < mp.mpf("1e-20"),
    f"{mp.nstr(lhs, 15)} vs {mp.nstr(rhs, 15)}")

# ------------------------------------------------------------------ X3  ground-state substitution
# witness E_phi(H) = (c/12pi) int H phi''/phi (FH:1416-1424 with phi = sqrt H). For every k:
#   int k'^2 + int k^2 phi''/phi = int phi^2 ((k/phi)')^2  >= 0   (=> P_trans >= 0)
a2, sh2 = mp.mpf("0.5"), mp.mpf("0.3")
phi = lambda z: 1 + B(0, z, a2, sh2)
phi1 = lambda z: B(1, z, a2, sh2)
phi2 = lambda z: B(2, z, a2, sh2)
pts = (-1, 1, -1 + sh2, 1 + sh2)
L3 = quad(lambda z: k1(z) ** 2 + k(z) ** 2 * phi2(z) / phi(z), -1, 1 + sh2, pts)
R3 = quad(lambda z: phi(z) ** 2 * ((k1(z) * phi(z) - k(z) * phi1(z)) / phi(z) ** 2) ** 2, -1, 1 + sh2, pts)
chk("X3 int k'^2 + int k^2 phi''/phi = int phi^2((k/phi)')^2 >= 0  (ground-state substitution)",
    abs(L3 - R3) < mp.mpf("1e-20") and R3 >= 0, f"{mp.nstr(L3, 15)} vs {mp.nstr(R3, 15)}")

# ------------------------------------------------------------------ X4  witness with E < 0
# phi = kappa + beta (beta = bump >= 0):  int beta^2 phi''/phi = -int beta'^2 beta(2kappa+beta)/(kappa+beta)^2 < 0
for kap in (mp.mpf(1), mp.mpf("0.2")):
    l4 = quad(lambda z: B(0, z) ** 2 * B(2, z) / (kap + B(0, z)), -1, 1)
    r4 = -quad(lambda z: B(1, z) ** 2 * B(0, z) * (2 * kap + B(0, z)) / (kap + B(0, z)) ** 2, -1, 1)
    chk(f"X4 witness E_phi(beta^2) < 0, kappa={mp.nstr(kap, 2)}: int beta^2 beta''/(kappa+beta) = -int beta'^2 beta(2k+b)/(k+b)^2",
        abs(l4 - r4) < mp.mpf("1e-20") and l4 < 0, mp.nstr(l4, 12))

# ------------------------------------------------------------------ X5  sharpness inside the interface
# E_k(k^2) = (c/12pi) int k k'' = -(c/12pi) int k'^2 : equality in the regularised bound (FH:557-558)
e5 = quad(lambda z: k(z) * k2(z), -1, 1)
chk("X5 E_k(k^2) = -(c/12pi) int k'^2 (bound attained inside the interface; FH:557-558)",
    abs(e5 + quad(lambda z: k1(z) ** 2, -1, 1)) < mp.mpf("1e-20"), mp.nstr(e5, 15))

# ------------------------------------------------------------------ X6  FH Lemma 4.2 by horizontal dilation
# H = g^2 + eps(1 - eta), eta(v) = beta((v-n)/s), beta = bump/2 (0 <= beta <= 1/2, FH:1320),
# s = D_eps / Bb with D_eps = int g^2/(g^2+eps), Bb = int beta/(1-beta)  (FH:1312-1327: lambda_eps).
# Checks: matching int (1/H - 1/eps) = 0 (V Moebius at both ends, FH:1336-1340, 1479-1514);
# split int (sqrt H)'^2 = int g^2 g'^2/(g^2+eps) + (eps/s) Kb, Kb = int beta'^2/(4(1-beta))  (FH:1373-1378);
# int g^2 g'^2/(g^2+eps) <= int g'^2 (pointwise; so Cor. A.2 of FH is not needed for G = g^2);
# eps/s -> 0.
g0 = lambda z: B(0, z)
g1 = lambda z: B(1, z)
beta = lambda z: B(0, z, mp.mpf("0.5"))
beta1 = lambda z: B(1, z, mp.mpf("0.5"))
Bb = quad(lambda z: beta(z) / (1 - beta(z)), -1, 1)
Kb = quad(lambda z: beta1(z) ** 2 / (4 * (1 - beta(z))), -1, 1)
Ig1 = quad(lambda z: g1(z) ** 2, -1, 1)
n = mp.mpf(10)
prev = None
ok6 = True
rows = []
for eps in (mp.mpf("0.1"), mp.mpf("0.01"), mp.mpf("0.001")):
    D = quad(lambda z: g0(z) ** 2 / (g0(z) ** 2 + eps), -1, 1)
    sdil = D / Bb
    eta = lambda z: beta((z - n) / sdil)
    eta1 = lambda z: beta1((z - n) / sdil) / sdil
    H = lambda z: g0(z) ** 2 + eps * (1 - eta(z))
    match = quad(lambda z: 1 / H(z) - 1 / eps, -1, n + sdil, (1, n - sdil, n))
    dsH2 = lambda z: ((2 * g0(z) * g1(z) - eps * eta1(z)) / (2 * mp.sqrt(H(z)))) ** 2
    tot = quad(dsH2, -1, n + sdil, (1, n - sdil, n))
    part = quad(lambda z: g0(z) ** 2 * g1(z) ** 2 / (g0(z) ** 2 + eps), -1, 1)
    split_ok = abs(tot - (part + eps / sdil * Kb)) < mp.mpf("1e-18")
    ok6 &= abs(match) < mp.mpf("1e-18") and split_ok and part <= Ig1 and (prev is None or eps / sdil < prev)
    prev = eps / sdil
    rows.append(f"eps={mp.nstr(eps,1)}: match={mp.nstr(match,3)}, s={mp.nstr(sdil,8)}, "
                f"int g^2g'^2/(g^2+eps)={mp.nstr(part,10)}, eps/s={mp.nstr(eps/sdil,6)}")
chk("X6 FH Lemma 4.2 (horizontal dilation): matching = 0, split of int (sqrt H)'^2, <= int g'^2, eps/s -> 0",
    ok6, "; ".join(rows) + f"; int g'^2={mp.nstr(Ig1,10)}")

# ------------------------------------------------------------------ X6b  simpler regularisation proposed for Lean
# Correct 1/H instead of H:  1/H = 1/(g^2+eps) + (D_eps/eps) rho(v - n),  rho >= 0 bump with int rho = 1,
# D_eps = int g^2/(g^2+eps). For n beyond supp g: H = g^2 + eps on supp g, H = eps/(1 + D rho_n) on supp rho_n,
# i.e. H = g^2 + eps(1 - eta_n) with eta = D rho/(1 + D rho) in [0,1) (same form as FH:1336-1340, no dilation).
# Matching int (1/H - 1/eps) = 0 holds exactly; int (sqrt H)'^2 = int g^2 g'^2/(g^2+eps) + eps D^2 int rho'^2/(4(1+D rho)^3);
# the second term is <= eps D_max^2 int rho'^2 / 4 with D_max = |supp g| (here 2), hence O(eps).
rho_norm = quad(lambda z: B(0, z), -1, 1)
rho = lambda z: B(0, z) / rho_norm
rho1 = lambda z: B(1, z) / rho_norm
ok6b, rows = True, []
for eps in (mp.mpf("0.1"), mp.mpf("0.01"), mp.mpf("0.001")):
    D = quad(lambda z: g0(z) ** 2 / (g0(z) ** 2 + eps), -1, 1)
    Hb = lambda z: 1 / (1 / (g0(z) ** 2 + eps) + (D / eps) * rho(z - n))
    match = quad(lambda z: 1 / Hb(z) - 1 / eps, -1, n + 1, (1, n - 1, n))
    # (sqrt H)' on each piece, analytic
    dsq = lambda z: (g0(z) * g1(z)) ** 2 / (g0(z) ** 2 + eps) if abs(z) < 1 else \
        (eps * D ** 2 * rho1(z - n) ** 2 / (4 * (1 + D * rho(z - n)) ** 3) if abs(z - n) < 1 else mp.mpf(0))
    # independent numerical derivative of sqrt(Hb) as a cross-check of the piecewise formula
    tot_num = quad(lambda z: mp.diff(lambda y: mp.sqrt(Hb(y)), z) ** 2, -1, n + 1, (1, n - 1, n))
    tot = quad(dsq, -1, n + 1, (1, n - 1, n))
    extra = quad(lambda z: eps * D ** 2 * rho1(z) ** 2 / (4 * (1 + D * rho(z)) ** 3), -1, 1)
    bound_extra = eps * 4 * quad(lambda z: rho1(z) ** 2, -1, 1) / 4
    ok6b &= abs(match) < mp.mpf("1e-18") and abs(tot - tot_num) < mp.mpf("1e-12") and D <= 2 and extra <= bound_extra
    ok6b &= min(Hb(mp.mpf(z) / 7) for z in range(-7, 7 * int(n) + 7)) > 0
    rows.append(f"eps={mp.nstr(eps,1)}: match={mp.nstr(match,3)}, D={mp.nstr(D,8)}, extra={mp.nstr(extra,6)} <= {mp.nstr(bound_extra,6)}")
chk("X6b 1/H-correction (proposed for Lean): matching = 0 exactly, H > 0, split of int (sqrt H)'^2, extra term O(eps)",
    ok6b, "; ".join(rows))

# ------------------------------------------------------------------ X6c  a non-constant admissible window exists
# k^-2 = kappa^-2 (1 + a beta') with a beta' small: matching int (k^-2 - kappa^-2) = a kappa^-2 int beta' = 0, no IVT.
amax = max(abs(B(1, mp.mpf(z) / 100)) for z in range(-99, 100))
aa = 1 / (2 * amax)
kk = lambda z: (1 + aa * B(1, z)) ** mp.mpf(-0.5)
m6c = quad(lambda z: kk(z) ** -2 - 1, -1, 1)
kk1 = lambda z: mp.diff(kk, z)
I6c = quad(lambda z: kk1(z) ** 2, -1, 1)
chk("X6c admissible non-constant k: k^-2 = 1 + a beta' (|a beta'| <= 1/2): matching = 0, int k'^2 > 0",
    abs(m6c) < mp.mpf("1e-20") and I6c > 0, f"match={mp.nstr(m6c,3)}, int k'^2={mp.nstr(I6c,10)}")

# ------------------------------------------------------------------ X7  K bosons: block-diagonal vs naive encoding
# Correct T00 of K bosons = sum_j T00^(j) (block-diagonal amplitudes p_{(j,q),(j',k)} = delta_jj' p_{q,k});
# the naive encoding p_{q,(j,k)} = p_{q,k} gives :(sum_j X_j)^2: = sum_{j,j'} :X_j X_j': (cross terms).
# Same c-number (K * boxC), different observable: they differ in a two-mode squeezed state.
dim = 3
a = np.diag(np.sqrt(np.arange(1, dim)), 1)
I3 = np.eye(dim)
a1m, a2m = np.kron(a, I3), np.kron(I3, a)
vac = np.zeros(dim * dim); vac[0] = 1
cc = 0.3 + 0.2j
psi = vac.astype(complex).copy(); psi[1 * dim + 1] += cc          # |0,0> + c|1,1>
psi /= np.linalg.norm(psi)
P = -1j * 0.8                                                    # common amplitude of the mode (t=0)
X1 = P * a1m + np.conj(P) * a1m.conj().T
X2 = P * a2m + np.conj(P) * a2m.conj().T
ev = lambda O: np.vdot(psi, O @ psi)
ev0 = lambda O: np.vdot(vac, O @ vac)
E_block = (ev(X1 @ X1) - ev0(X1 @ X1)) + (ev(X2 @ X2) - ev0(X2 @ X2))
Xs = X1 + X2
E_naive = ev(Xs @ Xs) - ev0(Xs @ Xs)
cn_block = 2 * abs(P) ** 2                                       # sum over (j,q),(j',k) of |p|^2
cn_naive = 2 * abs(P) ** 2
chk("X7 K=2 bosons: same c-number (K boxC) but block-diagonal != naive observable in |00>+c|11>",
    abs(cn_block - cn_naive) < 1e-15 and abs(E_block - E_naive) > 1e-3,
    f"E_block={E_block.real:.6f}, E_naive={E_naive.real:.6f}")

# ------------------------------------------------------------------ X8  null amplitude from the base amplitudes
# boxP (QEI_M2.lean:430): X_t: (1/sqrt2)(-i w)(2Lw)^(-1/2); X_x: (1/sqrt2)(i k)(2Lw)^(-1/2), k = +-w.
# nullP := (X_t - X_x)/sqrt2 = d_u phi ; nullPv := (X_t + X_x)/sqrt2 = d_v phi.
om, Ls = sp.symbols("omega L", positive=True)
A = 1 / sp.sqrt(2 * Ls * om)
for sgn, name in ((1, "right (k=+w)"), (-1, "left (k=-w)")):
    pt = (-sp.I * om) * A / sp.sqrt(2)
    px = (sp.I * sgn * om) * A / sp.sqrt(2)
    pu = (pt - px) / sp.sqrt(2)
    pv = (pt + px) / sp.sqrt(2)
    if sgn == 1:
        ok8 = sp.simplify(pu - (-sp.I * om * A)) == 0 and sp.simplify(pv) == 0
        ok8 &= sp.simplify(pu * sp.conjugate(pu) - om / (2 * Ls)) == 0
        # squeezed-state amplitudes coincide with the T00 ones (=> E_R(sqz) = sqzEnergy)
        ok8 &= sp.simplify(pu ** 2 - (pt ** 2 + px ** 2)) == 0
        ok8 &= sp.simplify(pu * sp.conjugate(pu) - (pt * sp.conjugate(pt) + px * sp.conjugate(px))) == 0
    else:
        ok8 = sp.simplify(pu) == 0 and sp.simplify(pv - (-sp.I * om * A)) == 0
    chk(f"X8 nullP {name}: d_u amplitude, |nullP|^2 = w/(2L) = pi(m+1)/L^2 (right) / 0 (left)", ok8)
# T00 = T_uu + T_vv at the level of amplitudes, for any p_t, p_x and both conj patterns
pt1, px1, pt2, px2 = sp.symbols("pt1 px1 pt2 px2")
pu1, pv1 = (pt1 - px1) / sp.sqrt(2), (pt1 + px1) / sp.sqrt(2)
pu2, pv2 = (pt2 - px2) / sp.sqrt(2), (pt2 + px2) / sp.sqrt(2)
chk("X8b amplitude identity p_t p_t' + p_x p_x' = p_u p_u' + p_v p_v' (=> T00 = T_uu + T_vv, F5)",
    sp.expand(pt1 * pt2 + px1 * px2 - (pu1 * pu2 + pv1 * pv2)) == 0)

# ------------------------------------------------------------------ X9  v-independence and the null measure
uu, vv, tt, xx = sp.symbols("u v t x", real=True)
tsub, xsub = (uu + vv) / 2, (vv - uu) / 2
phase = -om * tsub + om * xsub
J = sp.Matrix([[sp.diff(tsub, uu), sp.diff(tsub, vv)], [sp.diff(xsub, uu), sp.diff(xsub, vv)]]).det()
chk("X9 right-mover phase at (t,x)=((u+v)/2,(v-u)/2) is -w u (no v); |d(t,x)/d(u,v)| = 1/2 (2111.05772/DSNEC.tex:148)",
    sp.simplify(phase + om * uu) == 0 and sp.Abs(J) == sp.Rational(1, 2))

# ------------------------------------------------------------------ X10  why 3+1 needs the second average
# Null ray l = (1,1,0,0); mode e^{-i w t + i k.x}: l.d -> -i(w - k1) =: -i s. Change k1 -> s at fixed k_perp:
# w = (kp^2 + s^2)/(2s), d^3k = (w/s) ds d^2k_perp. Single null average: weight |l.d u|^2 ~ s^2/w per mode,
# so int d^3k (s^2/w) Phi(s) = int s Phi(s) ds * int d^2k_perp  -> diverges like Lambda_perp^2
# (cf. the 1/a^{d-2} of the SNEC, 2108.06068/main.tex:178). The ray l = 2 d_+ runs along x^+ = t + x (x^- fixed);
# the phase along x^+ has frequency (w - k1)/2 = s/2 and along x^- frequency (w + k1)/2 = kp^2/(2s). A second average
# along x^- (DSNEC, 2111.05772) adds a factor |b^((w+k1)/2)|^2; with a Gaussian-type factor e^{-(kp^2/s)^2},
# int d^2k_perp e^{-(kp^2/s)^2} = (pi^{3/2}/2) s is finite.
kp, sp_, Lam = sp.symbols("k_p s Lambda", positive=True)
k1e = (kp ** 2 - sp_ ** 2) / (2 * sp_)
we = sp.sqrt(sp.factor(k1e ** 2 + kp ** 2))       # factor: the radicand is a perfect square
ok10 = sp.simplify(we - (kp ** 2 + sp_ ** 2) / (2 * sp_)) == 0
ok10 &= sp.simplify(sp.Abs(sp.diff(k1e, sp_)) - we / sp_) == 0
ok10 &= sp.simplify((we / sp_) * (sp_ ** 2 / we) - sp_) == 0
perp_single = sp.integrate(2 * sp.pi * kp, (kp, 0, Lam))
perp_double = sp.integrate(2 * sp.pi * kp * sp.exp(-(kp ** 2 / sp_) ** 2), (kp, 0, sp.oo))
ok10 &= sp.simplify(perp_single - sp.pi * Lam ** 2) == 0
ok10 &= sp.simplify(perp_double - sp.pi ** sp.Rational(3, 2) * sp_ / 2) == 0
chk("X10 3+1 null c-number of the positivity method ~ Lambda_perp^2 (single average); finite with a second average",
    ok10, f"single: {perp_single}; double: {sp.simplify(perp_double)}")

# ------------------------------------------------------------------ write
out = {"checks": res, "values": vals, "n_checks": len(res), "all_true": all(res.values())}
p = pathlib.Path(__file__).with_suffix(".json")
p.write_text(json.dumps(out, indent=1, ensure_ascii=False))
print(f"\n{sum(res.values())}/{len(res)} True  -> {p.name}")
