#!/bin/sh
# Run from the directory containing both Lean sources, after fetching the cache.
set -eu
umask 077
unset CDPATH LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT ELAN_TOOLCHAIN
export CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export BLIS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_THREAD_LIMIT=1

fail_check() { printf '%s\n' "$*" >&2; exit 1; }
[ "$#" -le 1 ] || fail_check "Usage: sh recheck.sh [path/to/mathlib4]"
proof=$(pwd -P)
[ -f DeterministicCPE.lean ] && [ -f Replay.lean ] || fail_check "Run from the proof directory"
cd -P "${1:-./cpe-check}"
[ -f lake-manifest.json ] && [ -f lean-toolchain ] || fail_check "Expected the mathlib root"
[ "$(git rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b ] || fail_check "Wrong mathlib revision"
status=$(git status --porcelain --untracked-files=normal)
[ -z "$status" ] || fail_check "Use a clean mathlib checkout"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/cpe.XXXXXXXXXX")
obj=$tmp/DeterministicCPE.olean
trap 'rm -f "$obj" "$tmp/out" "$tmp/err"; rmdir "$tmp"' 0
trap 'exit 1' HUP INT TERM
check_lean() {
    if ! lake env lean "$@" >"$tmp/out" 2>"$tmp/err" || [ -s "$tmp/err" ]; then
        cat "$tmp/out" "$tmp/err" >&2
        fail_check "Lean failed or wrote to stderr"
    fi
}
check_lean --githash
[ "$(cat "$tmp/out")" = 6caaee842e9495688c1567e78c0e68dbb96942aa ] || fail_check "Wrong Lean revision"
set -- -j1 -DElab.async=false -Dinternal.cmdlineSnapshots=false -DwarningAsError=true "--root=$proof"
check_lean "$@" -o "$obj" "$proof/DeterministicCPE.lean"
if [ -s "$tmp/out" ] || [ ! -s "$obj" ]; then
    cat "$tmp/out" >&2
    fail_check "Expected a silent compilation and a fresh proof object"
fi
check_lean "$@" --run "$proof/Replay.lean" "$obj"
# Accept only the checker's report vocabulary. PASS must be unique and last.
awk '
    done { exit 1 }
    /^objects=1 replayed=[1-9][0-9]* theorems=[1-9][0-9]*$/ { first++; next }
    /^skipped implementations=[0-9]+$/ { skipped++; next }
    /^no logical dependencies on skipped implementations$/ { safe++; next }
    /^reachable axiom (propext|Classical\.choice|Quot\.sound)$/ { reached[$3]++; next }
    /^checked root Langford\.[A-Za-z0-9_.]+$/ { if (roots[$3]++) exit 1; nroots++; next }
    /^from zero imports: kernel calls=[1-9][0-9]* constants=[1-9][0-9]*$/ { second++; next }
    /^checked axiom type (propext|Classical\.choice|Quot\.sound)$/ { typed[$4]++; next }
    /^PASS$/ { done=1; next }
    { exit 1 }
    END {
        if (!done || first!=1 || skipped!=1 || safe!=1 || second!=1 ||
            nroots!=35 || roots["Langford.shared_counterexample"]!=1 || roots["Langford.shared_above_cutoff"]!=1) exit 1
        split("propext Classical.choice Quot.sound", names, " ")
        for (i in names) if (reached[names[i]]!=1 || typed[names[i]]!=1) exit 1
    }
' "$tmp/out" || { cat "$tmp/out" >&2; fail_check "Unexpected replay output"; }
cat "$tmp/out"
