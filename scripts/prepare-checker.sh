#!/usr/bin/env bash
# Run with an empty, private tools directory as argument. Leaves the archive there.
set -euo pipefail
. "$HOME/.elan/env"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
[[ $# = 1 ]]
mkdir -p "$1"
cd "$1"
tag=v4.37.0-rc2
bin=lean-4.37.0-rc2-linux/bin/con-ron
archive=lean-4.37.0-rc2-linux.tar.zst
repo=https://raw.githubusercontent.com/PalomarRegistry/PalomarSubmission/main
[[ ! -e "$bin" && ! -e "$archive" && ! -e table.json ]]
curl -fLsS --retry 3 -o table.json "$repo"/checker-revisions.json
python3 -B - <<'PY'
import json
c = json.load(open('table.json'))['checkers']['leanprover/lean4:v4.36.0']
if c != {
    'release_tag': 'v4.37.0-rc2',
    'release_commit': '97c12b4b3a30da846df0acb6ea9bedffa21428ea',
    'archive_sha256': '21f6c1950765a2fcfd34d9925904fe0032f85ca0601df147037b38b3fe0a1ce6',
    'binary_sha256': {'con-ron':'ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de'}
}:
    raise SystemExit('Checker mapping changed. Review the official table before updating.')
print(c, flush=True)
PY
curl -fsSL --retry 3 -o "$archive" "https://github.com/leanprover/lean4/releases/download/$tag/$archive"
echo "21f6c1950765a2fcfd34d9925904fe0032f85ca0601df147037b38b3fe0a1ce6  $archive" | sha256sum -c -
tar --zstd -xf "$archive" "$bin"
echo "ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de  $bin" | sha256sum -c -
sha256sum table.json "$bin"
"$bin" --help
