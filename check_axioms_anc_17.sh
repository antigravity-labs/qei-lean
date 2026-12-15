#!/bin/zsh
# Reproduces axioms.log in a temporary directory and checks the result, without touching the published files.
#
# What it does:
#  1. Copies the seven Lean files and the three scripts that produced axioms.log (check_axioms.sh, compila.sh,
#     coverage_decls.pl) into a new temporary directory INSIDE this one (.check_tmp.XXXXXX).
#  2. Runs check_axioms.sh there.  It compiles the files one at a time with `lake env lean` (never `lake build`),
#     in dependency order: QEI_M1 and QEI_Fourier, then QEI_M2 (imports both), QEI_M3 (imports QEI_M2), QEI_CFT
#     (imports QEI_M3) and QEI_Null (imports QEI_CFT); QEI_Schwarz has no local import.  The compiled files that later
#     files import go to .olean/ inside the temporary directory, and stale ones are refused.  Every declaration gets
#     `#check` and `#print axioms`.
#  3. Checks the new log: exit status 0 for each file, the SHA-256 of each file equals the one of the file here, every
#     declaration of every file is printed (coverage), no error, no `sorry`, and every declaration depends at most on
#     propext, Classical.choice and Quot.sound (counted again here, independently of check_axioms.sh).
#  4. Compares the new log with the published axioms.log: from the first file section on, both must be identical
#     (the header records the date, the name of the Lake project and the Lean build, which may differ).
#  5. Keeps the new log as axioms.rerun.log and deletes the temporary directory.
#
# Usage, from this directory:
#   cd lean && lake exe cache get && cd ..          # fetches Mathlib (revision pinned in lean/lake-manifest.json)
#   LAKE_DIR=lean ./check_axioms_anc_17.sh
# or, with an existing Lake project that already has the same Mathlib revision built:
#   LAKE_DIR=/path/to/that/project ./check_axioms_anc_17.sh
# Exit status: 0 = all checks pass; 1 = a check fails; 2 = set-up problem (no Lake project, wrong Mathlib, ...).
set -u
D="$(cd "$(dirname "$0")" && pwd)"
FILES=(QEI_M1.lean QEI_Fourier.lean QEI_M2.lean QEI_M3.lean QEI_Schwarz.lean QEI_CFT.lean QEI_Null.lean)
SCRIPTS=(check_axioms.sh compila.sh coverage_decls.pl)

# ---- Lake project ($LAKE_DIR is taken relative to the caller's directory)
if [[ -n "${LAKE_DIR:-}" ]]; then LD="${LAKE_DIR:A}"
elif [[ -d "$D/lean/.lake/packages/mathlib" ]]; then LD="$D/lean"
else echo "No Lake project with Mathlib: run 'cd lean && lake exe cache get' first, or set LAKE_DIR." >&2; exit 2; fi
[[ -d "$LD/.lake/packages/mathlib" ]] || { echo "No Mathlib in $LD/.lake/packages/mathlib." >&2; exit 2; }
mrev () { perl -0ne 'print $1 if /"rev":\s*"([0-9a-f]+)",\s*"name":\s*"mathlib"/' "$1"; }
WANT=$(mrev "$D/lean/lake-manifest.json")
HAVE=$(git -C "$LD/.lake/packages/mathlib" rev-parse HEAD 2>/dev/null || mrev "$LD/lake-manifest.json")
[[ -n "$WANT" && "$HAVE" == "$WANT" ]] || { echo "Mathlib revision ${HAVE:-unknown} in $LD; expected $WANT (lean/lake-manifest.json)." >&2; exit 2; }
for f in $FILES $SCRIPTS axioms.log; do [[ -f "$D/$f" ]] || { echo "missing: $f" >&2; exit 2; }; done

# ---- temporary directory inside this one, always deleted
T=$(mktemp -d "$D/.check_tmp.XXXXXX") || exit 2
trap 'rm -rf "$T"' EXIT
trap 'exit 130' INT TERM
for f in $FILES $SCRIPTS; do cp -p "$D/$f" "$T/"; done
chmod +x "$T/check_axioms.sh" "$T/compila.sh"
echo "Compiling the seven files in $T (Mathlib $WANT, Lake project $(basename "$LD")); this takes several minutes."
(cd "$T" && LAKE_DIR="$LD" nice -n 10 ./check_axioms.sh) > "$T/run.out" 2>&1
RC=$?
cat "$T/run.out"
NEW="$T/axioms.log"; PUB="$D/axioms.log"
[[ $RC -eq 0 && -s "$NEW" ]] || { echo "FAIL: check_axioms.sh exit $RC"; exit 1; }
cp "$NEW" "$D/axioms.rerun.log"

FAIL=0
bad () { echo "FAIL: $*"; FAIL=1; }
# per-file results
TOTAL=0
for f in $FILES; do
  sec=$(awk -v h="===== $f " 'index($0,h)==1{p=1;next} /^===== |^COVERAGE /{p=0} p' "$NEW")
  [[ -n "$sec" ]] || { bad "$f: no section in the log"; continue; }
  print -r -- "$sec" | grep -qx "EXIT 0" || bad "$f: Lean exit status is not 0"
  sha=$(shasum -a 256 "$D/$f" | cut -d" " -f1)
  print -r -- "$sec" | grep -qx "SHA256 $f $sha" || bad "$f: SHA-256 in the log differs from the file"
  so=$(print -r -- "$sec" | awk -v f="$f" '$1=="STANDARD_ONLY" && $2==f {print $3}')
  [[ "$so" == <->/<-> && "${so%/*}" == "${so#*/}" ]] || bad "$f: STANDARD_ONLY $so"
  TOTAL=$((TOTAL + ${so#*/}))
  grep -qx "COVERAGE $f missing: none  (anonymous instances: [0-9]*, listed by their generated name)" "$NEW" \
    || bad "$f: coverage (a declaration is not printed)"
done
grep -q "^OLEAN_FAIL" "$NEW" && bad "an .olean could not be built"
grep -qx "SOURCE_SCAN 0" "$NEW" || bad "source scan: sorry/admit/opaque/native_decide/axiom found"
grep -q ": error" "$NEW" && bad "Lean reported errors"
grep -q "declaration uses" "$NEW" && bad "a declaration uses sorry"
# independent count of the #print axioms answers
STD='(propext|Classical\.choice|Quot\.sound)'
NREP=$(grep -cE "(does not depend on any axioms|depends on axioms: \[)" "$NEW")
NOK=$(grep -cE "does not depend on any axioms|depends on axioms: \[$STD(, $STD)*\]$" "$NEW")
[[ $NREP -eq $TOTAL && $NOK -eq $TOTAL ]] || bad "axiom answers: $NREP printed, $NOK standard, $TOTAL declarations"
# against the published log
EXPECT=$(awk '$1=="STANDARD_ONLY"{split($3,a,"/"); n+=a[2]} END{print n+0}' "$PUB")
[[ $TOTAL -eq $EXPECT ]] || bad "$TOTAL declarations; the published log has $EXPECT"
if diff <(sed -n '/^===== /,$p' "$PUB") <(sed -n '/^===== /,$p' "$NEW") > "$T/body.diff"; then
  echo "Body of the new log (from the first file section on) identical to the published axioms.log."
else
  bad "the new log differs from the published axioms.log (first lines of the diff below)"; head -20 "$T/body.diff"
fi
echo "Header differences (date, Lake project, Lean build; informative):"
diff <(sed '/^===== /,$d' "$PUB") <(sed '/^===== /,$d' "$NEW") || true

if [[ $FAIL -eq 0 ]]; then
  echo "PASS: $TOTAL/$TOTAL declarations in ${#FILES} files depend at most on [propext, Classical.choice, Quot.sound]; new log in axioms.rerun.log"
  exit 0
fi
echo "FAILED; new log in axioms.rerun.log"; exit 1
