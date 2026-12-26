#!/usr/bin/env bash
# The same solution export is checked by both kernels inside Lake's sandbox.
set -euo pipefail
cd "$(dirname "$0")/.."
. "$HOME/.elan/env"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export RAYON_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
unset LEAN_PATH LEAN_SRC_PATH
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
: "${CON_RON:?set absolute path to the con-ron from the registry checker table}"
[[ "$CON_RON" == /* && -x "$CON_RON" ]]
echo "ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de  $CON_RON" | sha256sum -c -
lean --version
sha256sum "$(lean --print-prefix)"/bin/{leanexport,leanchecker,lake} "$CON_RON"
mkdir -p .lake/audit
cfg=$(mktemp "$PWD/.lake/audit/local.XXXXXXXX")
python3 -B - "$cfg" "$CON_RON" <<'PY'
from pathlib import Path
import json, sys
c = json.loads(Path("comparator.json").read_text())
if set(c) != {'challenge_module','solution_module','theorem_names','permitted_axioms'}:
    raise ValueError('unexpected configuration')
if not c['theorem_names'] or c['permitted_axioms'] != ["propext", "Classical.choice", "Quot.sound"]:
    raise ValueError('bad target list or axioms')
c["external_kernels"] = {"con-ron": [sys.argv[2], "--jobs=2", "--verified"]}
print(c, flush=True)
Path(sys.argv[1]).write_text(json.dumps(c))
PY
/usr/bin/time -v lake comparator --config "$cfg" 2>&1 | python3 -Bu -c '
import sys, time
start = time.monotonic()
for line in sys.stdin:
    if any(w in line for w in ("Running ", "kernel accepts", "Exporting ", "Your solution")):
        print(f"[comparator +{time.monotonic()-start:.2f}s]", end=" ")
    print(line, end="")
'
