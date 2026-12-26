#!/usr/bin/env bash
# Foreground verification in an independent checkout after cache.sh.
set -euo pipefail
. "$HOME/.elan/env"
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1 GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
unset LEAN_PATH LEAN_SRC_PATH
: "${FCI_POLICY:?directory with registry snapshot}"
: "${CON_RON:?absolute path to the kernel}"
: "${CON_RON_ARCHIVE:?absolute path to the kernel release archive}"
[[ -d .lake/packages && ! -e .lake/build ]]
cgroup=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
stats() {
    printf 'Total seconds %d\n' "$SECONDS"
    if [[ -r "$cgroup/memory.peak" ]]; then
        printf 'cgroup %s\n' "$cgroup"
        for key in cpu.max memory.max memory.peak memory.events; do
            printf '%s ' "$key"
            cat "$cgroup/$key"
        done
    fi
}
trap stats EXIT
phase() {
    echo "Starting $* at $(date -u +%FT%TZ)"
    /usr/bin/time -f 'elapsed %e s, max process RSS %M KiB, exit %x' "$@"
    echo "Finished $* at $(date -u +%FT%TZ)"
}
lean --version
sha256sum Challenge.lean Solution.lean comparator.json
phase python3 -B scripts/check.py --installed --policy "$FCI_POLICY"
phase python3 -B scripts/generate.py --check
phase python3 -B scripts/four.py --check
phase python3 -B scripts/bose.py --check
phase bash scripts/interface.sh
phase bash scripts/compare.sh
python3 -B scripts/check.py --installed
du -sh .lake/build
echo "Local clean verification complete"
