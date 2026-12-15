"""Independent checks (SymPy / mpmath) for the E1 literature note fuentes/ext-cft/ESTRUCTURA-FH.md.

Fewster & Hollands 2005 (math-ph/0412028, Rev. Math. Phys. 17, 577), file
fuentes/ext-cft/fewster-hollands-2005/cft_RMP_v2.tex (cited as FH:line).

Conventions of the base (DISENO.md): Mathlib Fourier  F g(xi) = int exp(-2 pi i t xi) g(t) dt,
window f = g^2 with g real. Test window gA = (1 + t/2) exp(-t^2/2) (real, NOT even, changes sign
at t = -2), plus a Gaussian. Nothing here is copied from a Lean proof.

Run:  .venv/bin/python -I comprobaciones/ext_cft_fh.py   ->  comprobaciones/ext_cft_fh.json
"""
import json
import os
import sys

import mpmath as mp
import sympy as sp

mp.mp.dps = 30
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "ext_cft_fh.json")
checks, values = {}, {}


def record(name, ok, val=None):
    checks[name] = bool(ok)
    if val is not None:
        values[name] = val
    print(("OK  " if ok else "FAIL"), name, "" if val is None else val)


t, v, w, s, eps = sp.symbols("t v w s epsilon", real=True)
H = sp.Function("H", positive=True)


def schwarz(V, x):
    d1, d2, d3 = sp.diff(V, x), sp.diff(V, x, 2), sp.diff(V, x, 3)
    return d3 / d1 - sp.Rational(3, 2) * (d2 / d1) ** 2


# --- F1. Schwarzian, two forms (FH:521-523) -------------------------------------------------
Vf = sp.Function("V")
Vp = sp.diff(Vf(v), v)
form1 = schwarz(Vf(v), v)
form2 = -2 * sp.sqrt(Vp) * sp.diff(1 / sp.sqrt(Vp), v, 2)
record("F1 {V,v} = V'''/V' - 3/2 (V''/V')^2 = -2 sqrt(V') (1/sqrt(V'))''  (FH:521-523)",
       sp.simplify((form1 - form2).subs(Vp, sp.Symbol("q", positive=True))) == 0
       or sp.simplify(form1 - form2) == 0)

# --- F2. With V' = 1/H: {V,v} = -2 H^{-1/2} (H^{1/2})''  (FH:537-538) -----------------------
Vint = sp.Integral(1 / H(v), v)  # V' = 1/H
d1 = 1 / H(v)
d2 = sp.diff(d1, v)
d3 = sp.diff(d1, v, 2)
sch_H = d3 / d1 - sp.Rational(3, 2) * (d2 / d1) ** 2
target = -2 * H(v) ** sp.Rational(-1, 2) * sp.diff(sp.sqrt(H(v)), v, 2)
record("F2 V'=1/H  =>  {V,v} = -2 H^(-1/2) (sqrt H)''  (FH:537-538)",
       sp.simplify(sch_H - target) == 0)

# --- F3. Flanagan's anomaly Delta = (1/24pi){V,v}, i.e. c = 1 in FH's -(c/24pi){V,v} --------
# Flanagan 1997 (fuentes/flanagan-1997/9706006.tex:352-353, 376-386):
#   Delta(v) = lim_{w->v} d_v d_w { Hn(v-w) - Hn(V(v)-V(w)) },  Hn(x) = -(1/4pi)[ln|x| + i pi Theta(-x)].
# For w > v and V increasing both arguments are negative: the i*pi terms are equal constants and drop.
# (a) generic, symbolic: d_v d_w ln(V(w)-V(v)) = V'(v)V'(w)/(V(w)-V(v))^2 exactly; Taylor-expand in
#     s = w - v with V^{(k)}(v) = a_k (a_1 > 0) and take s -> 0.  (sp.limit on closed forms was found
#     to return a wrong 0 for V = sinh v + 2v, so the generic route + numerics is used instead.)
a1, a2, a3, a4, a5 = sp.symbols("a1:6", real=True)
dV_w = a1 + a2 * s + a3 * s ** 2 / 2 + a4 * s ** 3 / 6 + a5 * s ** 4 / 24
DV = a1 * s + a2 * s ** 2 / 2 + a3 * s ** 3 / 6 + a4 * s ** 4 / 24 + a5 * s ** 5 / 120
mixed_gen = -(1 / (4 * sp.pi)) * (1 / s ** 2 - a1 * dV_w / DV ** 2)
lim_gen = sp.simplify(sp.series(mixed_gen, s, 0, 1).removeO().subs(s, 0))
sch_gen = a3 / a1 - sp.Rational(3, 2) * (a2 / a1) ** 2
ok3 = sp.simplify(lim_gen - sch_gen / (24 * sp.pi)) == 0
values["F3 generic limit"] = str(lim_gen)
# (b) numeric, 4 test maps, two points, w - v = 1e-12 at 60 digits
mp.mp.dps = 60
for Vtest in [sp.exp(v), v + v ** 3 / 3, sp.sinh(v) + 2 * v, v + sp.Rational(1, 5) * sp.sin(v)]:
    G = -(1 / (4 * sp.pi)) * (sp.log(w - v) - sp.log(Vtest.subs(v, w) - Vtest))
    mfun = sp.lambdify((v, w), sp.diff(G, v, w), "mpmath")
    sfun = sp.lambdify(v, schwarz(Vtest, v) / (24 * sp.pi), "mpmath")
    for x0 in [mp.mpf("0.3"), mp.mpf("1.7")]:
        ok3 &= abs(mfun(x0, x0 + mp.mpf("1e-12")) - sfun(x0)) < mp.mpf("1e-9")
mp.mp.dps = 30
record("F3 Flanagan Delta(v) = (1/24pi){V,v} for 4 test maps (=> chiral free boson has c=1 in FH:516)", ok3)

# --- F4. Chiral free boson: central term of [T(v1),T(v2)] gives c = 1 (FH:451-452) ----------
# W(D) = <d_u phi(u) d_u phi(u')> = int_0^inf rho(k) e^{-ikD} dk, rho = k/(4pi) (same as
# Flanagan's mode expansion 9706006.tex:287-290). Wick: central part of [T,T] = 2(W(D)^2 - W(-D)^2).
k, K, kk = sp.symbols("k K kk", positive=True)
rho = k / (4 * sp.pi)
conv = sp.integrate(rho.subs(k, kk) * rho.subs(k, K - kk), (kk, 0, K))
record("F4a (rho*rho)(K) = K^3/(96 pi^2)", sp.simplify(conv - K ** 3 / (96 * sp.pi ** 2)) == 0,
       str(sp.simplify(conv)))
# W^2(D) - W^2(-D) = int_R K^3/(96pi^2) e^{-iKD} dK = (1/96pi^2) (i d/dD)^3 [2 pi delta(D)]
#                 = (i^3 2pi / 96 pi^2) delta''' ;  times 2 (Wick) = coefficient of delta'''(v1-v2)
coef = 2 * sp.I ** 3 * 2 * sp.pi / (96 * sp.pi ** 2)
c_sym = sp.Symbol("c")
fh_coef = sp.I * (-c_sym / (24 * sp.pi))  # FH:451-452: i(... - c/(24pi) delta''')
csol = sp.solve(sp.Eq(coef, fh_coef), c_sym)
record("F4b central term 2(W^2(D)-W^2(-D)) = -(i/24pi) delta''' = FH (Tcomm) with c = 1", csol == [1],
       str(csol))

# --- F5. T_00 = T_R(t-x) + T_L(t+x) for the free boson (FH:437, AEI2012:2067) ----------------
pt, px = sp.symbols("phi_t phi_x", real=True)
pu = (pt - px) / 2  # d/du with u = t - x
pv = (pt + px) / 2  # d/dv with v = t + x
record("F5 (1/2)(phi_t^2+phi_x^2) = phi_u^2 + phi_v^2  (T_R = :phi_u^2:, base X_Q = d_Q phi/sqrt2)",
       sp.expand(sp.Rational(1, 2) * (pt ** 2 + px ** 2) - (pu ** 2 + pv ** 2)) == 0)

# --- Windows ---------------------------------------------------------------------------------
gA = (1 + t / 2) * sp.exp(-t ** 2 / 2)
gG = sp.exp(-t ** 2 / 2)


def int_dg2(g):
    return sp.integrate(sp.diff(g, t) ** 2, (t, -sp.oo, sp.oo))


I_A, I_G = sp.simplify(int_dg2(gA)), sp.simplify(int_dg2(gG))
values["int gA'^2"] = str(I_A)
values["int gG'^2"] = str(I_G)


def fourier_mathlib(g):
    xi = sp.Symbol("xi", real=True)
    Fg = sp.integrate(sp.exp(-2 * sp.pi * sp.I * t * xi) * g, (t, -sp.oo, sp.oo))
    return xi, sp.simplify(Fg)


# --- F6. Plancherel with derivative in Mathlib convention: int g'^2 = 4pi^2 int xi^2 |Fg|^2 ----
ok6 = True
for name, g, I in [("gA", gA, I_A), ("gG", gG, I_G)]:
    xi, Fg = fourier_mathlib(g)
    absF2 = sp.simplify(Fg * sp.conjugate(Fg))
    rhs = sp.simplify(4 * sp.pi ** 2 * sp.integrate(xi ** 2 * absF2, (xi, -sp.oo, sp.oo)))
    ok6 &= sp.simplify(rhs - I) == 0
    values[f"F6 {name} 4pi^2 int xi^2|Fg|^2"] = str(rhs)
record("F6 int g'^2 = 4 pi^2 int xi^2 |F g|^2 (Mathlib convention; gA and Gaussian)", ok6)

# --- F7. Constants: FH with c_L=c_R=1 (FH:1578-1582) vs base FE; chiral pieces ----------------
# FH static worldline: -(c_L+c_R)/(12 pi) int (d sqrt G)^2, G = g^2  -> (c_L=c_R=1) -(1/6pi) int g'^2
# Base (DISENO E6): 2 int_0^inf vacC = (1/4pi) int g'^2 = pi int xi^2 |Fg|^2.
# Chiral FE-method c-number: vacC splits evenly over the 2 chiralities, so per chirality
# 2 int_0^inf (vacC/2) = pi int_0^inf u^2 |Fg|^2 = (pi/2) int_R u^2|Fg|^2 = (1/8pi) int g'^2.
ok7 = True
for name, g, I in [("gA", gA, I_A), ("gG", gG, I_G)]:
    xi, Fg = fourier_mathlib(g)
    absF2 = sp.simplify(Fg * sp.conjugate(Fg))
    m2 = sp.integrate(xi ** 2 * absF2, (xi, -sp.oo, sp.oo))
    FE = sp.simplify(sp.pi * m2)
    FH1 = sp.simplify(sp.Rational(2, 1) * sp.pi / 3 * m2)
    chiral_FE = sp.simplify(sp.pi * sp.integrate(xi ** 2 * absF2, (xi, 0, sp.oo)))
    ok7 &= sp.simplify(FE - I / (4 * sp.pi)) == 0
    ok7 &= sp.simplify(FH1 - I / (6 * sp.pi)) == 0
    ok7 &= sp.simplify(FH1 / FE - sp.Rational(2, 3)) == 0
    # chiral: gA is not even, but |F gA|^2 is even (g real), so the half-line moment is half
    ok7 &= sp.simplify(chiral_FE - I / (8 * sp.pi)) == 0
    values[f"F7 {name}: FE, FH(c=1 both), chiral-FE"] = [str(FE), str(FH1), str(chiral_FE)]
record("F7 FE=(1/4pi)int g'^2=pi int xi^2|Fg|^2; FH(c_L=c_R=1)=(1/6pi)int g'^2=(2pi/3)int xi^2|Fg|^2; "
       "ratio 2/3; chiral FE-method = 1/(8pi) vs FH chiral 1/(12pi)", ok7)

# --- F8. FH's d/dv sqrt(G) convention (FH:1222-1228) with G = g^2: int (d sqrt G)^2 = int g'^2 --
# gA vanishes at t = -2 with gA'(-2) != 0: sqrt(G) = |gA| has a kink there; FH's rule sets the
# derivative to 0 at that single point (measure zero).
fA = sp.lambdify(t, gA, "mpmath")
dfA = sp.lambdify(t, sp.diff(gA, t), "mpmath")


def dsqrtG(x):
    G = fA(x) ** 2
    if G == 0:
        return mp.mpf(0)
    return (2 * fA(x) * dfA(x)) / (2 * mp.sqrt(G))


lhs8 = mp.quad(lambda x: dsqrtG(x) ** 2, [-mp.inf, -2, 0, mp.inf])
rhs8 = mp.mpf(sp.N(I_A, 30))
record("F8 FH (distrder) with G = gA^2: int (d sqrt G)^2 = int gA'^2 (numeric, kink at t=-2)",
       abs(lhs8 - rhs8) < mp.mpf("1e-20"), [mp.nstr(lhs8, 20), mp.nstr(rhs8, 20)])

# --- F9. Integration by parts of the anomaly (FH:540-546; Flanagan 9706006.tex:423-425) ------
# -(c/24pi) int H {V,v} dv = (c/12pi) int sqrt(H) (sqrt H)'' = -(c/12pi) int ((sqrt H)')^2,
# for H = gA^2 + eps (strictly positive, (sqrt H)' decays): numeric, c = 1.
for epsv in [mp.mpf("0.1"), mp.mpf("0.01")]:
    Hs = gA ** 2 + sp.Float(str(epsv), 30)
    rootH = sp.sqrt(Hs)
    a1 = sp.lambdify(t, -Hs * (-2 * Hs ** sp.Rational(-1, 2) * sp.diff(rootH, t, 2)) / (24 * sp.pi), "mpmath")
    a2 = sp.lambdify(t, -sp.diff(rootH, t) ** 2 / (12 * sp.pi), "mpmath")
    q1 = mp.quad(a1, [-mp.inf, -4, -2, 0, 2, mp.inf])
    q2 = mp.quad(a2, [-mp.inf, -4, -2, 0, 2, mp.inf])
    record(f"F9 IBP of anomaly, H = gA^2 + {epsv}: -(1/24pi) int H{{V,v}} = -(1/12pi) int (sqrt H)'^2",
           abs(q1 - q2) < mp.mpf("1e-18"), [mp.nstr(q1, 18), mp.nstr(q2, 18)])

# --- F10. FH Lemma 4.2 (lem:xine): V_{n,eps}(v) = v/eps + alpha on both sides (FH:1491-1507) ---
# Needs int_{-R}^{S} (1/H_{n,eps} - 1/eps) dv = 0 with H = G + eps(1 - eta_{n,eps}), supports disjoint,
# lambda_eps = (1/|supp G|) int G/(G+eps), eta scaled by lambda_eps and int eta/(1-eta) = |supp G|.
def bump(x, a, b):
    if x <= a or x >= b:
        return mp.mpf(0)
    y = (x - a) / (b - a)
    return mp.e ** (-1 / (y * (1 - y)))


Gf = lambda x: bump(x, -1, 1) * mp.e ** 2  # supp G = [-1,1], |supp G| = 2
supp = mp.mpf(2)
eta0 = lambda x, A: A * bump(x, 0, 1)
# choose amplitude A so that 0 <= eta <= 1/2 and int eta/(1-eta) = |supp G| (needs a wide bump)
eta_w = mp.mpf(12)  # eta(x) = A * bump(x/eta_w, 0, 1) on (0, eta_w)
fA_amp = lambda A: mp.quad(lambda x: (A * bump(x / eta_w, 0, 1)) / (1 - A * bump(x / eta_w, 0, 1)),
                           [0, eta_w]) - supp
Aamp = mp.findroot(fA_amp, mp.mpf("8"))
peak = Aamp * bump(mp.mpf("0.5"), 0, 1)
ok10 = peak <= mp.mpf("0.5")
for epsv in [mp.mpf("0.5"), mp.mpf("0.05")]:
    lam = mp.quad(lambda x: Gf(x) / (Gf(x) + epsv), [-1, 0, 1]) / supp
    n0 = mp.mpf(3)
    eta_n = lambda x: Aamp * bump(((x - n0) / lam) / eta_w, 0, 1)
    tot = (mp.quad(lambda x: 1 / (Gf(x) + epsv) - 1 / epsv, [-1, 0, 1])
           + mp.quad(lambda x: 1 / (epsv * (1 - eta_n(x))) - 1 / epsv, [n0, n0 + lam * eta_w / 2, n0 + lam * eta_w]))
    ok10 &= abs(tot) < mp.mpf("1e-15")
    values[f"F10 eps={epsv}: int(1/H - 1/eps)"] = mp.nstr(tot, 5)
values["F10 eta amplitude, peak"] = [mp.nstr(Aamp, 10), mp.nstr(peak, 10)]
record("F10 FH Lemma (lem:xine): the eta-correction makes V' = 1/H Moebius (v/eps+alpha) at both ends", ok10)

# --- F11. N free bosons: FE-type box/continuum bound scales with N = c, FH with c -------------
Nsym = sp.Symbol("N", positive=True, integer=True)
record("F11 N copies: FE-type constant N/(4pi) vs FH (c_L+c_R)/(12pi) = N/(6pi); ratio 2/3 for all N",
       sp.simplify((2 * Nsym / (12 * sp.pi)) / (Nsym / (4 * sp.pi)) - sp.Rational(2, 3)) == 0)

# --- F12. Consistency only (not a test of FH): exact box infimum (Bogoliubov, read from
# diseno_m1m2.json, gA, L = 10, 40 modes) vs the continuum FH/Flanagan value -(1/6pi) int gA'^2.
# Different settings (box, Casimir vacuum, truncation): we only record that inf >= -FH(c=1).
dj = json.load(open(os.path.join(os.path.dirname(OUT), "diseno_m1m2.json")))
inf_box = None
for key, val in dj.get("values", dj).items():
    if isinstance(val, dict) and "inf_over_states" in val and "gA" in key:
        inf_box = mp.mpf(val["inf_over_states"])
fh_gA = -mp.mpf(sp.N(I_A, 30)) / (6 * mp.pi)
fe_gA = -mp.mpf(sp.N(I_A, 30)) / (4 * mp.pi)
record("F12 (consistency) box inf (gA, L=10, 40 modes) >= -(1/6pi) int gA'^2 (FH c=1, continuum)",
       inf_box is not None and inf_box >= fh_gA,
       {"inf_box": mp.nstr(inf_box, 8), "FH_c1": mp.nstr(fh_gA, 8), "FE": mp.nstr(fe_gA, 8),
        "inf/FH": mp.nstr(inf_box / fh_gA, 5), "FH/FE": mp.nstr(fh_gA / fe_gA, 5)})

summary = {"n_checks": len(checks), "n_true": sum(checks.values())}
print(summary)
with open(OUT, "w") as fh:
    json.dump({"checks": checks, "values": values, "summary": summary}, fh, indent=1, default=str)
sys.exit(0 if all(checks.values()) else 1)
