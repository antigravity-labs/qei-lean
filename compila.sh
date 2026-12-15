#!/bin/zsh
# Line 17: compile ONE Lean file alone (with nice), writing its .olean to .olean/ so that later
# files can `import` it (QEI_M2 imports QEI_M1 and QEI_Fourier; QEI_M3 imports QEI_M2).
# Never lake build/update/cache.
#
# Stale-olean guard.
#  - audit r1, finding 10: next to each .olean we store the SHA-256 of the source it was built from
#    (.olean/X.src.sha256).
#  - audit r3, R3-6: we ALSO store, in .olean/X.deps, one line per local import
#        <import> <SHA-256 of its source> <SHA-256 of its .olean>
#    as they were when X.olean was built.
#  Before compiling a file, every local `import QEI_*`, and recursively everything it imports, must
#  satisfy: (a) its .olean exists and was built from the CURRENT source; (b) its .deps file exists and
#  each recorded import still has the same source SHA AND the same .olean SHA.  Otherwise we stop
#  (rebuild in dependency order: M1, Fourier, M2, M3).  So an .olean compiled against an older (or
#  merely regenerated) .olean of one of its imports is refused, not silently used.
# Usage: ./compila.sh QEI_Fourier.lean
D="$(cd "$(dirname "$0")" && pwd)"
# Lake project that provides Mathlib (arbitraje r1, H1 de Lean): $LAKE_DIR if set (relative paths are taken from the
# caller's directory); otherwise ./lean if Mathlib has been fetched there (`cd lean && lake exe cache get`);
# otherwise the author's local project ../../JobchainMath.  ./lean and JobchainMath both pin Mathlib fc4f59e5 (v4.36.0).
if [[ -n "$LAKE_DIR" ]]; then LD="${LAKE_DIR:A}"
elif [[ -d "$D/lean/.lake/packages/mathlib" ]]; then LD="$D/lean"
else LD="$D/../../JobchainMath"; fi
[[ -d "$LD" ]] || { echo "no Lake project at $LD (set LAKE_DIR)" >&2; exit 2; }
F="$1"; mkdir -p "$D/.olean"
[[ -f "$D/$F" ]] || { echo "no such file: $F" >&2; exit 2; }

sha () { shasum -a 256 "$1" | cut -d" " -f1; }
local_imports () { grep -E '^import QEI_' "$1" | awk '{print $2}'; }

typeset -A SEEN
verify () {  # $1 = module name (e.g. QEI_M2); returns 0 if its .olean and its whole import closure are current
  local IMP="$1"
  [[ -n "${SEEN[$IMP]}" ]] && return 0
  local SRC="$D/$IMP.lean" OL="$D/.olean/$IMP.olean" REC="$D/.olean/$IMP.src.sha256" DEPS="$D/.olean/$IMP.deps"
  if [[ ! -f "$SRC" ]]; then echo "MISSING SOURCE: $IMP.lean" >&2; return 1; fi
  local CUR=$(sha "$SRC")
  if [[ ! -f "$OL" || ! -f "$REC" || "$(cat "$REC")" != "$CUR" ]]; then
    echo "STALE OLEAN: $IMP.olean was not built from the current $IMP.lean ($CUR). Run ./compila.sh $IMP.lean first." >&2
    return 1
  fi
  if [[ ! -f "$DEPS" ]]; then
    echo "NO DEPS RECORD: .olean/$IMP.deps missing (built before audit r3, R3-6). Run ./compila.sh $IMP.lean first." >&2
    return 1
  fi
  local DEP DSRC DOL
  while read -r DEP DSRC DOL; do
    [[ -z "$DEP" ]] && continue
    if [[ ! -f "$D/$DEP.lean" || "$(sha "$D/$DEP.lean")" != "$DSRC" ]]; then
      echo "STALE OLEAN: $IMP.olean was built against another $DEP.lean. Rebuild $DEP then $IMP (dependency order)." >&2
      return 1
    fi
    if [[ ! -f "$D/.olean/$DEP.olean" || "$(sha "$D/.olean/$DEP.olean")" != "$DOL" ]]; then
      echo "STALE OLEAN: $IMP.olean was built against another $DEP.olean (regenerated since). Run ./compila.sh $IMP.lean again." >&2
      return 1
    fi
  done < "$DEPS"
  # every current local import must be recorded (no import added after the build)
  local I2
  for I2 in $(local_imports "$SRC"); do
    grep -q "^$I2 " "$DEPS" || { echo "STALE OLEAN: $IMP.olean has no record of import $I2. Run ./compila.sh $IMP.lean again." >&2; return 1; }
    verify "$I2" || return 1
  done
  SEEN[$IMP]=1
  return 0
}

IMPORTS=($(local_imports "$D/$F"))
for IMP in $IMPORTS; do verify "$IMP" || exit 3; done

# Snapshot what we compile against (taken BEFORE compiling, recorded only on success).
SHA=$(sha "$D/$F")
DEPLINES=""
for IMP in $IMPORTS; do
  DEPLINES+="$IMP $(sha "$D/$IMP.lean") $(sha "$D/.olean/$IMP.olean")"$'\n'
done
BASE="${F%.lean}"
rm -f "$D/.olean/$BASE.src.sha256" "$D/.olean/$BASE.deps"
cd "$LD" || exit 2
nice -n 10 lake env sh -c 'LEAN_PATH="$LEAN_PATH:$0/.olean" exec lean --root="$0" -o "$0/.olean/${1%.lean}.olean" "$0/$1"' "$D" "$F"
RC=$?
if [[ $RC -eq 0 ]]; then
  # the imports must not have changed while we were compiling
  for IMP in $IMPORTS; do
    if [[ "$DEPLINES" != *"$IMP $(sha "$D/$IMP.lean") $(sha "$D/.olean/$IMP.olean")"* ]]; then
      echo "IMPORT CHANGED DURING COMPILATION: $IMP. Not recording; rebuild." >&2; exit 4
    fi
  done
  echo "$SHA" > "$D/.olean/$BASE.src.sha256"
  printf "%s" "$DEPLINES" > "$D/.olean/$BASE.deps"
fi
exit $RC
