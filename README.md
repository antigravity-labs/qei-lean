# qei-lean

Lean 4 proofs and checks for the paper "Machine-checked quantum energy inequalities in 1+1 dimensions: the massless scalar field in a box and a conditional Fewster–Hollands bound", by Jose Bay (Antigravity Labs, antigravity.com).

These are the same files as the ancillary files of the arXiv submission (folder `anc/` there); in this repository they are at the top level. The tag `arxiv-v1` marks the version submitted to arXiv.

License: Apache-2.0 (see `LICENSE`).


All paths are relative to the root of this repository.

## Lean proofs (Lean `v4.36.0`, Mathlib `v4.36.0`, revision `fc4f59e5`, pinned in `lean/lake-manifest.json`)

| File | Content |
|---|---|
| `QEI_M1.lean` | CCR in a `*`-algebra, states, normal ordering, Lemma 1, the interface `QEIHyp`, Wintner–Wielandt, Fock model |
| `QEI_Fourier.lean` | Fourier analysis and the c-numbers |
| `QEI_M2.lean` | unsplitting, the box (Theorem 1), the continuum interface (Proposition 1); imports `QEI_M1`, `QEI_Fourier` |
| `QEI_M3.lean` | all modes (Theorem 2), witnesses with negative energy, limits; imports `QEI_M2` |
| `QEI_CFT.lean` | K bosons (Theorem 3); imports `QEI_M3` |
| `QEI_Null.lean` | null QEI and double smearing (Theorems 5 and 6); imports `QEI_CFT` |
| `QEI_Schwarz.lean` | Schwarzian identity and Fewster–Hollands interface (Lemma 2, Theorem 4); only Mathlib |

- `lean/lakefile.toml`, `lean/lean-toolchain`, `lean/lake-manifest.json`: a Lake project used only to fetch Mathlib.
- `check_axioms.sh` (zsh): compiles the files one at a time in dependency order (`lake env lean`), writing the compiled
  files that later files import to `.olean/` and refusing stale ones (`compila.sh` compiles a single file;
  `coverage_decls.pl` lists every declaration of a file, to check that all of them are printed). It then rewrites
  `axioms.log` with `#check` and `#print axioms` for each of the 397 declarations, the SHA-256 of each `.lean` file,
  and a header with the SHA-256 of the three scripts, the Lean version reported by Lake and the Mathlib revision
  (pinned in the manifest and checked out). Expected: `EXIT 0` for each file, `STANDARD_ONLY <file> n/n`,
  `COVERAGE <file> missing: none` and `SOURCE_SCAN 0`; every declaration depends at most on
  `[propext, Classical.choice, Quot.sound]`.
- `axioms.log`: the run used for the paper.

- `check_axioms_anc_17.sh` (zsh): the same check, without touching the published files. It copies the seven `.lean`
  files and the three scripts into a temporary directory inside this one (`.check_tmp.XXXXXX`), refuses a Lake project
  whose Mathlib revision is not the pinned one, runs `check_axioms.sh` there (so the compiled files go to
  `.check_tmp.XXXXXX/.olean/`; never `lake build`), and checks the new log: `EXIT 0` and the SHA-256 of each file,
  coverage, no error and no `sorry`, and, counted again independently, every declaration depending at most on
  `[propext, Classical.choice, Quot.sound]`. From the first file section on, the new log must be identical to the
  published `axioms.log` (its header records the date, the Lake project and the Lean build). It keeps the new log as
  `axioms.rerun.log`, deletes the temporary directory and ends with `PASS: 397/397 ...` (exit status 0).

### To reproduce

```
cd lean && lake exe cache get && cd ..
LAKE_DIR=lean ./check_axioms_anc_17.sh      # verifies, leaves axioms.log untouched
LAKE_DIR=lean ./check_axioms.sh             # or: regenerates axioms.log in place (writes .olean/ here)
```

Or, with an existing Lake project that already has Mathlib `fc4f59e5` built: `LAKE_DIR=/path/to/that/project ./check_axioms_anc_17.sh`.

What has been tested, with `LAKE_DIR` pointing to an existing build of the same Mathlib revision (Lean `v4.36.0`, macOS
arm64): `./check_axioms.sh`, run on a fresh copy of this directory, reproduces `axioms.log` except for its first line
(the date); and `./check_axioms_anc_17.sh`, run in this directory unpacked from the submitted archive, ends with
`PASS: 397/397` and the same log apart from the date. The download step `lake exe cache get` itself was not exercised
in these tests.

## Symbolic and numerical checks (Python 3.12; versions in `requirements.txt`)

Each script writes the `.json` next to it, and every check recorded there must be `true`: the entries of `"checks"`
in most files, of `"results"` in `comprobaciones/null_constantes.json`, and every boolean entry of
`comprobaciones/qei_constantes.json`, which stores its checks as top-level booleans next to the computed values
(strings and floats).

- `qei_checks.py` → `qei_checks.json` (57 checks): the main checks (constants, conventions, the box, the examples).
- `comprobaciones/`: `diseno_m1m2.py` (design of the box), `qei_constantes.py` (constants of the literature),
  `ext_cft_fh.py` (Fewster–Hollands constants), `ext_diseno.py` (design of the conformal and null extensions),
  `null_constantes.py` (null constants), each with its `.json`.
- `articulo/ledger_checks.py` → `.json`: translations between the Lean statements and the literature.
- `articulo/bogoliubov_casimir.py` → `.json`: minimum of the smeared energy over the states of the truncated box
  (Bogoliubov transformation) and comparison with the Casimir-shifted Flanagan bound.

Run from this directory, e.g. `python3 -I qei_checks.py`, `python3 -I comprobaciones/diseno_m1m2.py`,
`python3 -I articulo/bogoliubov_casimir.py`. Some comments in the scripts are in Spanish. Comments and some check
names cite the author's working notes, which are not included: notes on the sources (`fuentes/…:line`) and labels of
the design notes (`E1`, `E2`, `X7`, `Y1`–`Y4`, …); the computations do not read them.

## The numbers of the paper

`articulo/make_numbers.py` (Python 3 with SymPy) generates `numbers.tex` (the macros with every number of the paper),
`lean_listing.tex` (Fig. 1, copied from the `.lean` files and from `axioms.log`) and `lean_unicode.tex` from the files
above; copies of the three outputs are in `articulo/`. It reads exactly these files, all in this directory: `axioms.log`;
the seven `QEI_*.lean`; `check_axioms.sh`, `compila.sh` and `coverage_decls.pl` (only their SHA-256, compared with the
header of `axioms.log`); `qei_checks.json` and `qei_checks.py` (from which it takes one smearing window);
`comprobaciones/{diseno_m1m2,qei_constantes,ext_cft_fh,ext_diseno,null_constantes}.json`;
`articulo/ledger_checks.json`, `articulo/bogoliubov_casimir.json` and `articulo/notes_data.json`; and
`lean/lean-toolchain`, `lean/lake-manifest.json`. It locates them from its own path, so it can be run from any
directory, and it writes only into `articulo/`. It refuses to write anything if a check fails. In the author's tree it also
compares the Lean signatures quoted in the author's working notes with `axioms.log` and takes from the notes the date
of the novelty search and the end of the public Lean Zulip archive; it stores these three data in
`articulo/notes_data.json`. Here, where the notes are absent, it says so, skips that comparison and reads the three
data from `notes_data.json`; everything else is recomputed from the published files. From this directory:

```
python3 -I articulo/make_numbers.py --check   # writes nothing; exit 0 iff the three outputs are reproduced exactly
python3 -I articulo/make_numbers.py           # rewrites them in articulo/
```

Run on a fresh clone of this repository (or a copy of `anc/` unpacked from the submitted archive), `--check` ends with `CHECK OK`. Run it
before `./check_axioms.sh`, which rewrites `axioms.log` with a new date (the paper quotes the date of its run).
