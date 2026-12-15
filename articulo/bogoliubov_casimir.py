"""Convergence of the exact minimum of the box energy and comparison with Flanagan + the Casimir term.
NONE of this is in Lean: it is a numerical observation.

Same construction as comprobaciones/diseno_m1m2.py:199-240 (quadratic form H_g = sum_q int g^2 :X_q^2:,
Bogoliubov transformation), with F(g_A^2) in closed form (SymPy, Mathlib's convention
F h(xi) = int h(t) e^{-2 pi i t xi} dt), for the window g_A(t) = (1 + t/2) e^{-t^2/2} and L = 10.

For |n| <= M (2M modes), E_min(M) = 1/2 sum(eps_+) - 1/2 tr A is the minimum of the energy over the states of the
truncated box.  Every state of the truncated box is a state of a box with more modes (product with the vacuum of the
added modes), so E_min(M) does not increase with M and each value is an UPPER BOUND on the infimum over all states
of the box (checked: the sequence is monotone).

Compared with:
  Flanagan (continuum, Minkowski vacuum):        -A/6pi,  A = int g_A'^2 = 11 sqrt(pi)/16
  Casimir term (change of reference state):      (pi/6L^2) int g_A^2,  int g_A^2 = 9 sqrt(pi)/8
It is NOT claimed that E_min(M) -> -A/6pi + (pi/6L^2) int g^2: only the differences are recorded.

Run (from the parent directory of articulo/):  python3 -I articulo/bogoliubov_casimir.py
Writes articulo/bogoliubov_casimir.json; every entry of "checks" must be True.
"""
import json
import pathlib
import time

import mpmath as mp
import numpy as np
import sympy as sp

ART = pathlib.Path(__file__).resolve().parent
BASE = ART.parent
T0 = time.time()
checks, values = {}, {}


def chk(name, ok, val=None):
    checks[name] = bool(ok)
    if val is not None:
        values[name] = val
    print(f"[{time.time() - T0:6.1f}s] {bool(ok)}  {name}" + (f"   ({val})" if val is not None else ""), flush=True)


mp.mp.dps = 30
t, xi = sp.symbols("t xi", real=True)
pi = sp.pi
gA = (1 + t / 2) * sp.exp(-t**2 / 2)
# F(e^{-t^2})(xi) = sqrt(pi) e^{-pi^2 xi^2};  F(t^n h) = (i/2pi)^n d^n/dxi^n F(h)
G0 = sp.sqrt(pi) * sp.exp(-pi**2 * xi**2)
poly = sp.Poly(sp.expand((1 + t / 2) ** 2), t)          # g_A^2 = (1 + t + t^2/4) e^{-t^2}
Ff = sp.simplify(sum(cf * (sp.I / (2 * pi)) ** n * sp.diff(G0, xi, n)
                     for (n,), cf in poly.terms()))
Ff_n = sp.lambdify(xi, Ff, "mpmath")
# control: closed form against direct quadrature at three points
gA2_n = sp.lambdify(t, gA**2, "mpmath")
ctrl = max(abs(Ff_n(x0) - mp.quad(lambda s: gA2_n(s) * mp.exp(-2j * mp.pi * s * x0), [-mp.inf, 0, mp.inf]))
           for x0 in (mp.mpf("0.07"), mp.mpf("0.2"), mp.mpf("-0.33")))
chk("closed form of F(g_A^2) agrees with direct quadrature (3 points)", ctrl < mp.mpf(10) ** -20, float(ctrl))

A_exact = sp.integrate(sp.diff(gA, t) ** 2, (t, -sp.oo, sp.oo))
I_exact = sp.integrate(gA**2, (t, -sp.oo, sp.oo))
chk("int g_A'^2 = 11 sqrt(pi)/16 and int g_A^2 = 9 sqrt(pi)/8",
    sp.simplify(A_exact - 11 * sp.sqrt(pi) / 16) == 0 and sp.simplify(I_exact - 9 * sp.sqrt(pi) / 8) == 0)
chk("F(g_A^2)(0) = int g_A^2", abs(Ff_n(0) - mp.mpf(9) * mp.sqrt(mp.pi) / 8) < mp.mpf(10) ** -25)

Lv = 10.0
A_f = float(A_exact)
I_f = float(I_exact)
flan = -A_f / (6 * np.pi)
cas = np.pi / (6 * Lv**2) * I_f
target = flan + cas

cache = {}


def Ffc(x):
    key = round(x * Lv)                                  # arguments are integers / L
    assert abs(key - x * Lv) < 1e-9
    if key not in cache:
        cache[key] = complex(Ff_n(mp.mpf(key) / int(Lv)))
    return cache[key]


def bogoliubov(Mmax):
    modes = [n for n in range(-Mmax, Mmax + 1) if n != 0]
    nuv = [abs(n) / Lv for n in modes]
    wv = [2 * np.pi * v for v in nuv]
    kv = [2 * np.pi * n / Lv for n in modes]
    ps = [[-1j * wv[i] / np.sqrt(2) / np.sqrt(2 * Lv * wv[i]),
           1j * kv[i] / np.sqrt(2) / np.sqrt(2 * Lv * wv[i])] for i in range(len(modes))]
    n_ = len(modes)
    A = np.zeros((n_, n_), complex)
    B = np.zeros((n_, n_), complex)
    for j in range(n_):
        for k in range(n_):
            for q in range(2):
                A[j, k] += 2 * np.conj(ps[j][q]) * ps[k][q] * Ffc(nuv[k] - nuv[j])
                B[j, k] += 2 * np.conj(ps[j][q]) * np.conj(ps[k][q]) * Ffc(-nuv[j] - nuv[k])
    Mbig = np.block([[A, B], [B.conj(), A.conj()]])
    min_eig = float(np.linalg.eigvalsh((Mbig + Mbig.conj().T) / 2).min())
    s3 = np.diag([1] * n_ + [-1] * n_)
    ev = np.linalg.eigvals(s3 @ Mbig)
    eps = np.sort(ev.real)[n_:]
    return float(0.5 * eps.sum() - 0.5 * np.trace(A).real), min_eig, float(np.abs(ev.imag).max())


Ms = [10, 20, 30, 40]
rows = {}
for M in Ms:
    E, me, im = bogoliubov(M)
    rows[M] = {"modes": 2 * M, "E_min": E, "E_min - (Flanagan + Casimir)": E - target,
               "min eigenvalue of M (>= 0: H_g bounded below)": me, "max |Im eps|": im}
    print(M, rows[M], flush=True)

chk("H_g is bounded below for every truncation (M positive semidefinite, real symplectic spectrum)",
    all(r["min eigenvalue of M (>= 0: H_g bounded below)"] > -1e-10 and r["max |Im eps|"] < 1e-8 for r in rows.values()))
Es = [rows[M]["E_min"] for M in Ms]
chk("E_min(M) is non-increasing in M (more modes -> more states): each value is an upper bound on the infimum",
    all(Es[i + 1] <= Es[i] + 1e-14 for i in range(len(Es) - 1)), Es)
dm = json.loads((BASE / "comprobaciones" / "diseno_m1m2.json").read_text())
ref40 = dm["values"]["exact infimum >= proven bound, box L=10, 40 modes (gA)"]["inf_over_states"]
chk("M = 20 (40 modes) reproduces comprobaciones/diseno_m1m2.json", abs(rows[20]["E_min"] - ref40) < 1e-9,
    [rows[20]["E_min"], ref40])
gaps = [rows[M]["E_min - (Flanagan + Casimir)"] for M in Ms]
chk("E_min(M) - (Flanagan + Casimir) is positive and decreasing in M (observation; no limit is claimed)",
    all(g > 0 for g in gaps) and all(gaps[i + 1] < gaps[i] for i in range(len(gaps) - 1)), gaps)
chk("Flanagan + Casimir lies above the full-mode-sum (Fewster-Teo) bound -A/4pi + (pi/6L^2) int g^2",
    target > -(A_f / (4 * np.pi)) + cas)

values["L"] = Lv
values["Flanagan -A/6pi"] = flan
values["Casimir term (pi/6L^2) int g^2"] = cas
values["Flanagan + Casimir"] = target
values["E_min - Flanagan (Casimir-unshifted gap), M = 20"] = rows[20]["E_min"] - flan
values["rows"] = {str(M): rows[M] for M in Ms}
out = ART / "bogoliubov_casimir.json"
out.write_text(json.dumps({"n_checks": len(checks), "all_true": all(checks.values()), "checks": checks,
                           "values": values}, indent=1, default=float))
print(f"{sum(checks.values())}/{len(checks)} checks True -> {out}")
