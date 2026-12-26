#!/usr/bin/env bash
# Download only immutable registry tables to a new directory.
set -euo pipefail
. "$HOME/.elan/env"
cd "$(dirname "$0")/.."
python3 -B - "$1" <<'PY'
from pathlib import Path
import subprocess
import sys
from scripts.check import PIN, TABLES, ROOT, digest
dest = Path(sys.argv[1]).resolve()
if dest.is_relative_to(ROOT):
    raise SystemExit("keep the snapshot outside the source tree")
dest.mkdir(parents=True, exist_ok=False)
for name, expected in TABLES.items():
    f = dest / name
    f.parent.mkdir(exist_ok=True)
    url = "https://raw.githubusercontent.com/PalomarRegistry/PalomarSubmission/" + PIN + "/" + name
    subprocess.run(["curl", "-fLsS", "--retry", "3", "-o", f, url], check=True)
    if digest(f) != expected:
        raise SystemExit(f"table changed: {name}")
    print(expected, name)
PY
python3 -B scripts/check.py --policy "$1"
