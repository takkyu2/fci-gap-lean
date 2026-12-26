#!/usr/bin/env bash
# Fetch public dependencies and only the transitive Mathlib cache we use.
set -euo pipefail
. "$HOME/.elan/env"
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_TERMINAL_PROMPT=0
export MATHLIB_CACHE_DIR="$PWD/.lake/mathlib-cache"
unset LEAN_PATH LEAN_SRC_PATH
[[ ! -e .lake ]]
python3 -B scripts/check.py
lean --version
input=$(sha256sum lake-manifest.json)
mapfile -t imports < <(python3 -B - <<'PY'
from pathlib import Path
import re
paths = [Path("Challenge.lean"), Path("Solution.lean"), *Path("FCI").rglob("*.lean")]
roots = {n for f in paths for n in re.findall(r"(?m)^(?:public )?import (Mathlib\.\S+)", f.read_text())}
for n in sorted(roots):
    print(n)
PY
)
[[ ${#imports[@]} -gt 0 ]]
printf 'Fetching %d roots with dependencies\n' "${#imports[@]}"
/usr/bin/time -v lake exe cache get "${imports[@]}"
echo "$input" | sha256sum -c -
python3 -B scripts/check.py --installed
du -sh .lake/packages .lake/mathlib-cache
