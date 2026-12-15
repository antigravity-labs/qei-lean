"""Generates numbers.tex (the macros of the paper), lean_listing.tex (Fig. 1: statements copied from the Lean sources
and from axioms.log) and lean_unicode.tex (\\newunicodechar for the characters of Fig. 1) from:
  ../axioms.log                 (check_axioms.sh: #check and #print axioms of every declaration, SHA-256 of each .lean)
  ../QEI_*.lean                 (current SHA-256, lines, kinds of declaration, scan for sorry/admit/axiom)
  ../qei_checks.json            (numerical and symbolic checks, with the SHA-256 of the .lean files)
  ../comprobaciones/*.json      (design of the box, constants of the literature, Fewster-Hollands, extensions, null)
  ./ledger_checks.json          (translations between Lean statements and the literature)
  ./bogoliubov_casimir.json     (minimum over the states of the truncated box)
  ../lean/lean-toolchain, lake-manifest.json (Lean version and Mathlib revision)
It refuses to write anything if a check fails (assert).

Two modes, chosen automatically:
  * author mode, in the author's tree: also compares every Lean signature quoted in the working notes (LEDGER.md) with
    axioms.log, takes the date of the novelty search and the end of the public Zulip archive from the notes
    (../fuentes/novedad_articulo.md), checks that ../lean pins the same revisions as the local Lake project used for
    axioms.log (../../JobchainMath), and writes these three data to notes_data.json;
  * package mode, when those notes are absent (e.g. in the ancillary files): skips these comparisons with a warning
    and reads the three data from notes_data.json.  Everything else is recomputed from the published files.
Usage, from the directory that contains the .lean files (Python 3 with SymPy, see requirements.txt):
  python3 -I articulo/make_numbers.py           # (re)writes the three .tex files (and notes_data.json in author mode)
  python3 -I articulo/make_numbers.py --check   # writes nothing; exit 0 iff the outputs equal the files present
Macro conventions: signed numbers are in math mode ($\\bogInfGA$); percentages carry no % sign; fractions are SymPy
LaTeX.  Some comments and messages below are in Spanish.
"""
import hashlib
import json
import pathlib
import re
import sys

import sympy as sp

ART = pathlib.Path(__file__).resolve().parent
BASE = ART.parent
JM = BASE.parent.parent / "JobchainMath"
CHECK = "--check" in sys.argv[1:]
assert set(sys.argv[1:]) <= {"--check"}, "usage: make_numbers.py [--check]"
NOTES = [ART / "LEDGER.md", BASE / "fuentes/novedad_articulo.md", JM / "lake-manifest.json"]
AUTHOR = all(f.exists() for f in NOTES)
if not AUTHOR:
    WHAT = {NOTES[0]: "articulo/LEDGER.md (author's notes)",
            NOTES[1]: "fuentes/novedad_articulo.md (author's notes)",
            NOTES[2]: "the lake-manifest.json of the author's local Lake project (lean/lake-manifest.json is still read)"}
    print("package mode: " + "; ".join(WHAT[f] for f in NOTES if not f.exists())
          + " not found; the comparisons with the author's notes and local Lake project are skipped, and the search"
          " date, the end of the Zulip archive and the number of quoted signatures are read from notes_data.json",
          file=sys.stderr)
FILES = [("MOne", "QEI_M1.lean"), ("Fourier", "QEI_Fourier.lean"), ("MTwo", "QEI_M2.lean"),
         ("MThree", "QEI_M3.lean"), ("Schwarz", "QEI_Schwarz.lean"), ("CFT", "QEI_CFT.lean"),
         ("Null", "QEI_Null.lean")]
STD = "[propext, Classical.choice, Quot.sound]"
mac = {}


def put(name, value):
    assert re.fullmatch(r"[A-Za-z]+", name), f"nombre de macro no válido: {name}"
    assert name not in mac, f"macro repetida: {name}"
    mac[name] = str(value)


def fmt(x, sig=3):
    """x con `sig` cifras significativas, en decimal (sin notación e)."""
    x = float(x)
    if x == 0:
        return "0"
    s = f"{x:#.{sig}g}".rstrip(".")          # conserva los ceros finales significativos (0.0970)
    if "e" in s:
        m, e = s.split("e")
        return f"{m}\\times10^{{{int(e)}}}"
    return s


def pct(r, nd=0):
    return f"{100 * float(r):.{nd}f}"


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


# ------------------------------------------------------------------ axioms.log
ax = (BASE / "axioms.log").read_text()
sections = re.split(r"^===== ", ax, flags=re.M)[1:]
assert len(sections) == len(FILES), "axioms.log no tiene 7 secciones"
sigs = {}
tally = {"three": 0, "propext": 0, "none": 0}
n_decl_total = 0
for (key, fname), sec in zip(FILES, sections):
    head = sec.splitlines()[0]
    m = re.match(rf"{re.escape(fname)}\s+\((\d+) declarations\)", head)
    assert m, f"cabecera inesperada: {head}"
    n_decl = int(m.group(1))
    assert f"\nEXIT 0\n" in sec, f"{fname}: no compila (EXIT != 0)"
    assert ": error" not in sec and "declaration uses 'sorry'" not in sec, f"{fname}: error o sorry"
    cur = sha(BASE / fname)
    assert f"SHA256 {fname} {cur}" in sec, f"{fname}: axioms.log no corresponde al fichero actual"
    assert f"STANDARD_ONLY {fname} {n_decl}/{n_decl}" in sec, f"{fname}: algún enunciado usa otro axioma"
    # firmas: desde '<nombre> : ' hasta la línea de axiomas
    lines = sec.splitlines()[1:]
    cur_name, buf, n_print = None, [], 0
    for ln in lines:
        mm = re.match(r"^@?(QEI\.\S+) : ", ln)
        if mm and cur_name is None:
            cur_name, buf = mm.group(1), [ln]
            continue
        if cur_name and ln.startswith(f"'{cur_name}' "):
            sigs[cur_name] = "\n".join(buf)
            if ln.endswith("does not depend on any axioms"):
                tally["none"] += 1
            elif ln.endswith("depends on axioms: [propext]"):
                tally["propext"] += 1
            else:
                assert ln.endswith("depends on axioms: " + STD), f"axioma no estándar: {ln}"
                tally["three"] += 1
            n_print += 1
            cur_name = None
            continue
        if cur_name:
            buf.append(ln)
    assert n_print == n_decl, f"{fname}: {n_print} #print frente a {n_decl} declaraciones"
    n_decl_total += n_decl
    src = (BASE / fname).read_text()
    code = re.sub(r"/-.*?-/", "", src, flags=re.S)
    code = re.sub(r"--.*", "", code)
    assert not re.search(r"\b(sorry|admit|native_decide)\b|^\s*axiom\s|^\s*opaque\s", code, flags=re.M), \
        f"{fname}: paso sin demostrar o axioma nuevo"
    put(f"lines{key}", len(src.splitlines()))
    put(f"decls{key}", n_decl)
    put(f"sha{key}", cur[:8])
# cabecera de procedencia: el log lo ha escrito el check_axioms.sh ACTUAL (mismo
# SHA-256 que los scripts de la carpeta), con el Lean y la revisión de Mathlib que fija ../lean
head_ax = ax.split("\n===== ", 1)[0]
for script in ("check_axioms.sh", "compila.sh", "coverage_decls.pl"):
    assert f"SCRIPT_SHA256 {script} {sha(BASE / script)}" in head_ax, f"axioms.log no lo generó el {script} actual"
m_lv = re.search(r"^LEAN_VERSION Lean \(version ([\d.]+),", head_ax, flags=re.M)
m_mm = re.search(r"^MATHLIB_MANIFEST_REV ([0-9a-f]{40})$", head_ax, flags=re.M)
m_mc = re.search(r"^MATHLIB_CHECKOUT_REV ([0-9a-f]{40})$", head_ax, flags=re.M)
assert m_lv and m_mm and m_mc, "axioms.log sin cabecera de procedencia (LEAN_VERSION / MATHLIB_*_REV)"
cov = re.findall(r"^COVERAGE (\S+) missing: (.*?)\s\s", ax, flags=re.M)
assert len(cov) == 7 and all(m_ == "none" for _, m_ in cov), "cobertura incompleta en axioms.log"
assert re.search(r"^SOURCE_SCAN 0$", ax, flags=re.M), "SOURCE_SCAN != 0"
assert "OLEAN_FAIL" not in ax, "falló la construcción de algún .olean"
assert sum(tally.values()) == n_decl_total == len(sigs)
date = re.match(r"check_axioms\.sh\s+(\d{4})-(\d\d)-(\d\d)", ax)
MONTHS = ["January", "February", "March", "April", "May", "June", "July", "August", "September", "October",
          "November", "December"]
put("axiomsDate", f"{int(date.group(3))} {MONTHS[int(date.group(2)) - 1]} {date.group(1)}")
put("nFiles", len(FILES))
put("nDecls", n_decl_total)
put("nStandard", n_decl_total)          # todas: solo propext/Classical.choice/Quot.sound (o un subconjunto)
put("nStdThree", tally["three"])
put("nStdPropext", tally["propext"])
put("nStdNone", tally["none"])

# clases de declaración (mismo patrón que coverage_decls.pl); la suma debe dar las 385
kinds = {"theorem": 0, "lemma": 0, "def": 0, "abbrev": 0, "structure": 0, "instance": 0}
total_lines = 0
for _, fname in FILES:
    src = (BASE / fname).read_text()
    total_lines += len(src.splitlines())
    code = re.sub(r"--.*", "", re.sub(r"/-.*?-/", "", src, flags=re.S))   # sin comentarios ni docstrings
    for mm in re.finditer(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*"
                          r"(theorem|lemma|def|structure|abbrev|instance|class|inductive)\b", code, flags=re.M):
        kinds[mm.group(1)] = kinds.get(mm.group(1), 0) + 1
assert sum(kinds.values()) == n_decl_total, f"clases {kinds} no suman {n_decl_total}"
put("nTheorems", kinds["theorem"] + kinds["lemma"])
put("nDefs", kinds["def"] + kinds["abbrev"])
put("nStructures", kinds["structure"])
put("nInstances", kinds["instance"])
put("nLeanLines", total_lines)

# versión de Lean y de Mathlib: proyecto Lake publicado (../lean), que debe fijar EXACTAMENTE las mismas revisiones que
# el proyecto local JobchainMath con el que se generó axioms.log
LP = BASE / "lean"
tc = (LP / "lean-toolchain").read_text().strip()
put("leanVersion", re.search(r"v[\d.]+", tc).group(0))
man = json.loads((LP / "lake-manifest.json").read_text())
if AUTHOR:
    assert tc == (JM / "lean-toolchain").read_text().strip(), "lean/lean-toolchain != JobchainMath"
    manJ = json.loads((JM / "lake-manifest.json").read_text())
    assert [(p["name"], p["rev"]) for p in man["packages"]] == [(p["name"], p["rev"]) for p in manJ["packages"]], \
        "lean/lake-manifest.json no fija las mismas revisiones que JobchainMath"
ml = [p for p in man["packages"] if p["name"] == "mathlib"][0]
assert m_mm.group(1) == m_mc.group(1) == ml["rev"], "axioms.log: revisión de Mathlib distinta de la de ../lean"
assert "v" + m_lv.group(1) == re.search(r"v[\d.]+", tc).group(0), "axioms.log: versión de Lean distinta de ../lean"
put("mathlibVersion", ml["inputRev"])
put("mathlibRev", ml["rev"][:8])

# ------------------------------------------------------------------ LEDGER.md: firmas copiadas
notes = {}
if AUTHOR:
    led = (ART / "LEDGER.md").read_text()
    blocks = re.findall(r"^```lean axioms:(\S+)\n(.*?)\n```", led, flags=re.M | re.S)
    assert blocks, "LEDGER.md sin bloques de firma"
    for name, body in blocks:
        assert name in sigs, f"LEDGER.md cita {name}, que no está en axioms.log"
        assert body == sigs[name], f"LEDGER.md: la firma de {name} no es la de axioms.log"
    notes["nLedgerSigs"] = len(blocks)
    srcb = re.findall(r"^```lean source:(QEI_\w+\.lean):(\d+)-(\d+)\n(.*?)\n```", led, flags=re.M | re.S)
    for fname, a, b, body in srcb:
        lines_ = (BASE / fname).read_text().splitlines()[int(a) - 1:int(b)]
        assert body == "\n".join(lines_), f"LEDGER.md: el extracto {fname}:{a}-{b} no es el fuente actual"
    assert len(re.findall(r"^```lean", led, flags=re.M)) == len(blocks) + len(srcb), "bloque lean sin verificar en LEDGER.md"


# ------------------------------------------------------------------ comprobaciones
qc = json.loads((BASE / "qei_checks.json").read_text())
assert qc["all_true"] and all(qc["checks"].values()) and qc["n_checks"] == len(qc["checks"])
for _, fname in FILES:
    assert qc["values"][f"SHA256 {fname} (at check time)"] == sha(BASE / fname), f"qei_checks.json: SHA de {fname}"
put("nChecks", qc["n_checks"])
C = BASE / "comprobaciones"
dm = json.loads((C / "diseno_m1m2.json").read_text())
assert dm["n_true"] == dm["n_total"] == len(dm["checks"]) and all(dm["checks"].values())
qk = json.loads((C / "qei_constantes.json").read_text())
qk_b = [v for v in qk.values() if isinstance(v, bool)]
assert all(qk_b)
fh = json.loads((C / "ext_cft_fh.json").read_text())
assert fh["summary"]["n_true"] == fh["summary"]["n_checks"] == len(fh["checks"]) and all(fh["checks"].values())
ed = json.loads((C / "ext_diseno.json").read_text())
assert ed["all_true"] and all(ed["checks"].values()) and ed["n_checks"] == len(ed["checks"])
nc = json.loads((C / "null_constantes.json").read_text())
assert nc["all_true"] and all(nc["results"].values())
lc = json.loads((ART / "ledger_checks.json").read_text())
assert lc["all_true"] and all(lc["checks"].values()) and lc["n_checks"] == len(lc["checks"])
put("nChecksDesign", dm["n_total"])
put("nChecksConst", len(qk_b))
put("nChecksFH", fh["summary"]["n_checks"])
put("nChecksExtDesign", ed["n_checks"])
put("nChecksNull", len(nc["results"]))
put("nChecksLedger", lc["n_checks"])
put("nChecksAll", qc["n_checks"] + dm["n_total"] + len(qk_b) + fh["summary"]["n_checks"] + ed["n_checks"]
    + len(nc["results"]) + lc["n_checks"] + json.loads((ART / "bogoliubov_casimir.json").read_text())["n_checks"])


def qv(prefix):
    ks = [k for k in qc["values"] if k.startswith(prefix)]
    assert len(ks) == 1, f"qei_checks.json: {prefix} -> {ks}"
    return qc["values"][ks[0]]


# ------------------------------------------------------------------ ejemplo gA, L = 10 (E8, D14, D17, D18c)
gAc = qv("D18c Casimir:")["gA, L=10 (same window as E8/D14)"]
bog = dm["values"]["exact infimum >= proven bound, box L=10, 40 modes (gA)"]
inf_A, cnum40 = bog["inf_over_states"], bog["proven_bound"]
assert abs(inf_A - gAc["Bogoliubov infimum"]) < 1e-15 and abs(cnum40 - gAc["diseno_m1m2 40-mode c-number"]) < 1e-15
ft_full = float(gAc["full mode-sum bound"])                       # cota de FT99 sin aproximar (suma completa)
assert abs(ft_full + cnum40) < 1e-10, "c-número de 40 modos != suma completa (D18c)"
assert abs(float(gAc["FE - (pi/6L^2) int g^2"]) - ft_full) < 1e-9, "Casimir: FE - (pi/6L^2) int g^2 != FT99"
m2 = qc["values"]["M2 numbers"]
FE_A = m2["FE1 (1/4pi) int gA'^2"]
lean_A = -(FE_A + 2 * 3.141592653589793 / 10 * m2["int_0^inf u |FgA|^2"])
assert abs(lean_A - gAc["Lean bound"]) < 1e-12
lv = lc["values"]["B4 gA, L = 10: FE - corr <= 2 int boxC(N = inf) <= FE + corr, and 2 int boxC(N = inf) = FE - (pi/6L^2) int g^2 to 1e-7 (Casimir; independent mode sum, not the json)"]
# (la cuadratura de int_0^inf u|FgA|^2 en qei_checks.json tiene error relativo ~3e-9; el valor exacto es 5/(16 pi),
#  ledger_checks W3: por eso se compara con tolerancia 1e-8 y la macro usa el valor exacto)
CA = float(sp.sympify(lc["values"]["W3 C(gA) = int_0^inf u |F gA(u)|^2 du = 5/(16 pi) exactly, so the box correction (2pi/L) C(gA) is 1/16 at L = 10"]))
assert abs(CA - m2["int_0^inf u |FgA|^2"]) < 1e-8
assert abs(float(lv["2 int boxC(N=inf)"]) - ft_full) < 1e-10 and abs(float(lv["Lean bound FE + corr"]) + lean_A) < 1e-8, \
    "ledger_checks (suma de modos independiente) no reproduce D18c"
lean_A = -(FE_A + 2 * float(sp.pi) / 10 * CA)
put("Lex", 10)
put("nModesBog", 40)
put("FEgA", fmt(FE_A))
put("FEboundGA", fmt(-FE_A))
put("boxCorrGA", fmt(-lean_A - FE_A))
put("leanBoundGA", fmt(lean_A, 4))
put("ftBoundGA", fmt(-ft_full))
put("bogInfGA", fmt(inf_A))
put("bogOverFT", pct(inf_A / -ft_full))
put("bogOverLean", pct(inf_A / lean_A))
put("ftOverLean", pct(-ft_full / lean_A))
assert pct(inf_A / -ft_full) == pct(gAc["infimum / full mode-sum bound"]) and pct(inf_A / lean_A) == pct(gAc["infimum / Lean bound"])
bogG = dm["values"]["exact infimum >= proven bound, box L=10, 40 modes (gaussian sigma=1)"]
put("bogInfGG", fmt(bogG["inf_over_states"]))
put("cnumGG", fmt(bogG["proven_bound"]))
put("bogOverCnumGG", pct(bogG["ratio"]))
# testigo comprimido (D17 = forma cerrada de Lean sqzEnergy; S1 de ledger_checks la recalcula aparte)
m3 = qc["values"]["M3 numbers"]
sq = lc["values"]["S1 squeezed witness (Lean sqzEnergy, sqzCoef, sqzAmp, n = +1), gA, L = 10: Re E < 0, Im E = 0, -(FE + corr) <= Re E; the same number is the T_uu energy and >= -(FE/2 + corr/2)"]
assert abs(float(sq["E"]) - m3["D17 closed form"]) < 1e-12 and abs(m3["D17 E"] - m3["D17 closed form"]) < 1e-12
put("sqzE", fmt(m3["D17 closed form"]))
put("sqzOverLean", pct(m3["D17 E / Lean bound"]))
e2 = qc["values"]["E2 numbers"]
assert abs(e2["E_uu squeezed +1"] - m3["D17 closed form"]) < 1e-12
put("nullBoundGA", fmt(e2["null bound L=10 (gA)"]))
put("sqzOverNull", pct(e2["E_uu / null bound"]))
ds = qv("E2-7 (Y3)")["[D, (int a^2) E_uu, (int a^2) bound]"]
put("dsnecSqz", fmt(ds["squeezed +1"][0]))
put("dsnecBound", fmt(ds["squeezed +1"][2]))
put("intASq", fmt(e2["int a^2"]))
cw = qv("E1-10 ")
assert abs(cw["E(g^2)"] - cw["-(1/12pi) int k'^2"]) < 1e-15
put("cftWitnessE", fmt(cw["E(g^2)"]))
cd = qv("E1-14 ")
assert abs(cd["physE T (g^2)"] - cw["E(g^2)"]) < 1e-15
put("cftDensityLone", fmt(cd["int |T|"]))

# ------------------------------------------------------------------ caja frente a Fewster-Teo (D18) y Casimir (D18c)
d18 = qv("D18 Fewster-Teo cylinder vs Lean")
rowsG = {r["L"]: r for r in d18["gG = e^{-t^2/2}"]["rows"]}
put("ftOverLeanGGten", fmt(rowsG[10.0]["FT99/Lean"], 2))
put("ftOverLeanGGhundred", fmt(rowsG[100.0]["FT99/Lean"], 2))
put("ftGapGGhundred", pct(-rowsG[100.0]["(FT99-FE)/FE"], 2))
put("leanCorrGGhundred", pct(rowsG[100.0]["Lean corr/FE"], 1))
put("ftGapGGten", pct(-rowsG[10.0]["(FT99-FE)/FE"], 1))
put("gapRatioGG", f"{d18['gG = e^{-t^2/2}']['gap(L=50)/gap(L=100) [O(1/L^2) => 4]']:.2f}")
put("gapRatioGP", f"{d18['gP = (1 + t/2 + t^2/4) e^{-t^2/2}']['gap(L=50)/gap(L=100) [O(1/L^2) => 4]']:.2f}")
cas = qv("D18c Casimir:")
res_big = max(abs(float(r["residual"])) for w_ in ("gG = e^{-t^2/2}", "gP = (1 + t/2 + t^2/4) e^{-t^2/2}")
              for r in cas[w_]["rows"] if r["L"] >= 20)
res_ten = max(abs(float(r["residual"])) for w_ in ("gG = e^{-t^2/2}", "gP = (1 + t/2 + t^2/4) e^{-t^2/2}")
              for r in cas[w_]["rows"] if r["L"] == 10)
put("casimirResidualLarge", fmt(res_big, 2))
put("casimirResidualTen", fmt(res_ten, 2))
put("casimirDigits", 30)
put("boxLimitRatioFourHundred", f"{float(qv('D11 ').split()[-1]):.4f}")
# (añadido para el artículo, 15-dic) longitudes de caja que el texto nombra, leídas de las mismas claves/filas
assert 100.0 in rowsG and 10.0 in rowsG
put("Lhundred", int(100.0))
mgap = re.search(r"gap\(L=(\d+)\)/gap\(L=(\d+)\)", next(k for k in d18["gG = e^{-t^2/2}"] if k.startswith("gap(")))
assert mgap and int(mgap.group(2)) == 100
put("Lfifty", int(mgap.group(1)))
assert any(r["L"] >= 20 for w_ in cas for r in cas[w_]["rows"]) and any(r["L"] == 20 for r in cas["gG = e^{-t^2/2}"]["rows"])
put("Ltwenty", 20)
md11 = re.search(r"boxC\(L=(\d+)\)", next(k for k in qc["values"] if k.startswith("D11 ")))
assert md11
put("Lfourhundred", int(md11.group(1)))
m2g = dm["values"]["M2g box: C_box(100) within 1% of FE"]
put("boxGaussHundredPct", pct(m2g, 1))
d16 = qv("D16 two_integral_boxC_tendsto")
put("boxCsixty", f"{d16[-1][3]:.3f}")
put("Lsixty", int(d16[-1][0]))

# ------------------------------------------------------------------ constantes cerradas (SymPy, ledger_checks)
g1 = lc["values"]["G1 Gaussian (g^2 = normal density, width sigma): int g'^2 = 1/(4 sigma^2), FE -1/(16 pi sigma^2), Flanagan -1/(24 pi sigma^2), FH chiral -c/(48 pi sigma^2), null FE-type -1/(32 pi sigma^2), FE 3+1 -3/(256 pi^2 sigma^4), box correction (2pi/L) int_0^inf u|Fg|^2 = 1/(sqrt(8 pi) sigma L)"]
for name, key in [("gaussDgSq", "int g'^2"), ("gaussFE", "FE 1+1"), ("gaussFlanagan", "Flanagan"),
                  ("gaussFHc", "FH chiral, c"), ("gaussNullFE", "null FE-type"), ("gaussFEthree", "FE 3+1"),
                  ("gaussBoxCorr", "box correction")]:
    put(name, g1[key])
g2 = lc["values"]["G2 Lorentzian f = tau/(pi(t^2+tau^2)) (sqrt f is not Schwartz: constants only, outside the Lean theorems): int f'^2/f = 1/(2 tau^2); FE -1/(32 pi tau^2), Flanagan -1/(48 pi tau^2), FR95 (9410043.tex:539-546) -1/(8 pi tau^2); FR95/FE = 4, FR95/Flanagan = 6"]
put("lorFE", g2["FE 1+1"])
put("lorFlanagan", g2["Flanagan"])
put("lorFR", g2["FR95"])
put("lorFEthree", sp.latex(sp.sympify(qk["FE 4D massless bound for L"])))
put("ratioFRFlanagan", qk["FR2D / Flanagan (L)"])
put("ratioFlanaganFE", sp.latex(sp.Rational(2, 3)))
put("ratioChiralFH", sp.latex(sp.sympify(qv("E1-12 ")["ratio"])))
put("durationC", fmt(qk["C (duration) numeric"], 3))
put("QoneMax", fmt(qk["Q1 max (numeric)"], 5))
put("QoneArgmax", fmt(qk["Q1 argmax (numeric)"], 5))
put("dgASq", sp.latex(sp.sympify(lc["values"]["W1 int gA'^2 = 11 sqrt(pi)/16, int gA''^2 = 39 sqrt(pi)/32, int gA^2 = 9 sqrt(pi)/8"][0])))
f12 = fh["values"]["F12 (consistency) box inf (gA, L=10, 40 modes) >= -(1/6pi) int gA'^2 (FH c=1, continuum)"]
put("flanaganGA", fmt(float(f12["FH_c1"])))

# ------------------------------------------------------------------ convergencia del mínimo de la caja
bc = json.loads((ART / "bogoliubov_casimir.json").read_text())
assert bc["all_true"] and all(bc["checks"].values()) and bc["n_checks"] == len(bc["checks"])
bv = bc["values"]
assert abs(bv["Flanagan -A/6pi"] - float(f12["FH_c1"])) < 1e-9   # FH_c1 lleva 9 decimales, "Flanagan de bogoliubov_casimir != ext_cft_fh F12"
assert abs(bv["rows"]["20"]["E_min"] - inf_A) < 1e-9, "M = 20 != diseno_m1m2"
assert bv["L"] == 10.0
for M_, nm in (("10", "Ten"), ("20", "Twenty"), ("30", "Thirty"), ("40", "Forty")):
    put(f"bogInfM{nm}", fmt(bv["rows"][M_]["E_min"], 6))
    put(f"bogModesM{nm}", bv["rows"][M_]["modes"])
    assert bv["rows"][M_]["modes"] == 2 * int(M_)
    put(f"bogM{nm}", int(M_))
put("casimirTermGA", fmt(bv["Casimir term (pi/6L^2) int g^2"], 3))
put("flanaganCasimirGA", fmt(bv["Flanagan + Casimir"], 6))
put("bogGapMTen", fmt(bv["rows"]["10"]["E_min - (Flanagan + Casimir)"], 2))
put("bogGapMForty", fmt(bv["rows"]["40"]["E_min - (Flanagan + Casimir)"], 2))
put("bogMinusFlanaganGA", fmt(bv["E_min - Flanagan (Casimir-unshifted gap), M = 20"], 3))
put("nChecksBog", bc["n_checks"])

# ------------------------------------------------------------------ ventana a de la DSNEC (definida en qei_checks.py)
qsrc = (BASE / "qei_checks.py").read_text()
maw = re.findall(r"^aW = lambda v: \(1 \+ ([\d.]+) \* v\) \* np\.exp\(-v \*\* 2 / 2\)", qsrc, flags=re.M)
assert len(maw) == 1, "qei_checks.py: no encuentro la ventana a de E2-7"
put("aWinCoef", maw[0])

# (la discrepancia numérica de la DSNEC 4D de FFK, N6f de
#  comprobaciones/null_constantes.json, NO va en el artículo; se comunicará, si acaso, a los autores. Por eso ya no
#  se generan \dsnecPublished, \dsnecOwnFormula ni \dsnecExact.)

# ------------------------------------------------------------------ fecha de la búsqueda de novedad y Zulip público
if AUTHOR:
    bn = (BASE / "fuentes/novedad_articulo.md").read_text()
    mdate = re.search(r"^Fecha: \*\*(\d+)-dic-(\d{4})\*\*", bn, flags=re.M)
    assert mdate, "novedad_articulo.md sin fecha"
    notes["searchDate"] = f"{int(mdate.group(1))} December {mdate.group(2)}"
    mz = re.search(r"El archivo público sigue terminando el \*\*(\d+)-feb-(\d{4})\*\*", bn)
    assert mz, "novedad_articulo.md: no encuentro la fecha final del archivo público de Zulip"
    notes["zulipEnd"] = f"February {mz.group(2)}"
    notes_txt = json.dumps({"_comment": "written by make_numbers.py in author mode from the author's working notes "
                            "(LEDGER.md: number of Lean signatures quoted there and compared with axioms.log; "
                            "fuentes/novedad_articulo.md: date of the novelty search and end of the public Lean Zulip "
                            "archive); read in package mode", **notes}, indent=2, ensure_ascii=False) + "\n"
else:
    notes_txt = (ART / "notes_data.json").read_text()
    notes = json.loads(notes_txt)
assert set(notes) >= {"nLedgerSigs", "searchDate", "zulipEnd"}, "notes_data.json incompleto"
put("nLedgerSigs", notes["nLedgerSigs"])
put("searchDate", notes["searchDate"])
put("zulipEnd", notes["zulipEnd"])

# ------------------------------------------------------------------ recuadro de Lean (Fig. 1)
# Extractos LITERALES de los fuentes (sin las líneas de comentario /-- … -/) y la firma de axioms.log.
EXCERPTS = [("QEI_M1.lean", 51, 57), ("QEI_M1.lean", 61, 67), ("QEI_M1.lean", 102, 105),
            ("QEI_M2.lean", 431, 433), ("QEI_M2.lean", 125, 126), ("QEI_M2.lean", 518, 520)]
UNI = {"ι": r"\ensuremath{\iota}", "ℂ": r"\ensuremath{\mathbb{C}}", "→": r"\ensuremath{\to}",
       "∀": r"\ensuremath{\forall}", "ω": r"\ensuremath{\omega}", "ₗ": r"\ensuremath{_l}",
       "≤": r"\ensuremath{\le}", "∫": r"\ensuremath{\textstyle\int}", "∑": r"\ensuremath{\textstyle\sum}",
       "ν": r"\ensuremath{\nu}", "𝓢": r"\ensuremath{\mathcal{S}}", "ℝ": r"\ensuremath{\mathbb{R}}",
       "π": r"\ensuremath{\pi}", "𝓕": r"\ensuremath{\mathcal{F}}", "‖": r"\ensuremath{\|}",
       "⇑": r"\ensuremath{\Uparrow}", "∧": r"\ensuremath{\wedge}", "ℕ": r"\ensuremath{\mathbb{N}}",
       "⁻": r"\ensuremath{^{-}}", "¹": r"\ensuremath{^{1}}", "•": r"\ensuremath{\bullet}"}
lst = []
for fname, a, b in EXCERPTS:
    all_lines = (BASE / fname).read_text().splitlines()
    src_lines = all_lines[a - 1:b]
    # el extracto debe ser una declaración ENTERA: empieza en su cabecera y la línea siguiente está en blanco
    assert re.match(r"^(structure|def|theorem|lemma|abbrev) ", src_lines[0]), f"{fname}:{a}: no empieza en una declaración"
    assert b < len(all_lines) and all_lines[b].strip() == "", f"{fname}:{b}: la declaración sigue después del extracto"
    body = [ln for ln in src_lines if not re.match(r"^\s*/--.*-/\s*$", ln)]
    assert body and not any("/-" in ln or "-/" in ln for ln in body), f"{fname}:{a}-{b}: comentario sin quitar"
    lst.append(f"-- {fname}:{a}-{b} (doc comments omitted)")
    lst += body
lst.append("-- axioms.log: #check @QEI.qei_box_1p1 and #print axioms QEI.qei_box_1p1")
lst += sigs["QEI.qei_box_1p1"].splitlines()
lst.append("'QEI.qei_box_1p1' depends on axioms: " + STD)
assert ("'QEI.qei_box_1p1' depends on axioms: " + STD) in ax
bad = sorted({ch for ln in lst for ch in ln if ord(ch) > 127 and ch not in UNI})
assert not bad, f"caracteres sin traducción en el recuadro de Lean: {bad}"
used = sorted({ch for ln in lst for ch in ln if ord(ch) > 127})
outputs = {}
outputs["lean_unicode.tex"] = (                 # \newunicodechar solo vale en el preámbulo
    "% generated by make_numbers.py; do not edit by hand\n"
    + "".join(f"\\newunicodechar{{{ch}}}{{{UNI[ch]}}}\n" for ch in used))
outputs["lean_listing.tex"] = (
    "% generated by make_numbers.py from the .lean files and axioms.log; do not edit by hand\n"
    + "\\begin{verbatim}\n" + "\n".join(lst) + "\n\\end{verbatim}\n")
put("listingLines", len(lst))

outputs["numbers.tex"] = ("% generated by make_numbers.py; do not edit by hand\n"
                          + "".join(f"\\newcommand{{\\{k}}}{{{v}}}\n" for k, v in mac.items()))
if AUTHOR:
    outputs["notes_data.json"] = notes_txt
for k, v in mac.items():
    print(f"\\{k} = {v}")
if CHECK:
    diff = [n for n, txt in outputs.items() if not (ART / n).exists() or (ART / n).read_text() != txt]
    if diff:
        print(f"CHECK FAILED: {len(mac)} macros; differ from the files present: {', '.join(diff)}")
        sys.exit(1)
    print(f"CHECK OK: {len(mac)} macros; {', '.join(outputs)} identical to the files present")
else:
    for n, txt in outputs.items():
        (ART / n).write_text(txt)
    print(f"{len(mac)} macros -> {ART / 'numbers.tex'} ({'author' if AUTHOR else 'package'} mode); also "
          + ", ".join(n for n in outputs if n != "numbers.tex"))
