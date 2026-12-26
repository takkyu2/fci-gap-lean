#!/usr/bin/env bash
# Isolated local trial of Palomar's two Verso commands, without upload.
set -euo pipefail
. "$HOME/.elan/env"
cd "$(dirname "$0")/.."
: "${COMPARATOR_BWRAP:?set the bubblewrap executable}"
work=$(realpath "$1")
cmp Challenge.lean "$work/Challenge.lean"
cmp lean-toolchain "$work/lean-toolchain"
prefix=$(lean --print-prefix)
sha256sum Challenge.lean "$work/lakefile.toml" "$work/lake-manifest.json"
git -C "$work/.lake/packages/verso" rev-parse HEAD
sandbox=("$COMPARATOR_BWRAP" --unshare-all --new-session --die-with-parent --clearenv
  --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib64 /lib64
  --ro-bind /etc/alternatives /etc/alternatives --ro-bind /etc/ld.so.cache /etc/ld.so.cache
  --dev /dev --proc /proc --tmpfs /tmp --dir /tmp/home
  --ro-bind "$prefix" /opt/lean --bind "$work" /render --chdir /render
  --ro-bind "$work/Challenge.lean" /render/Challenge.lean
  --ro-bind "$work/lake-manifest.json" /render/lake-manifest.json
  --ro-bind "$work/lakefile.toml" /render/lakefile.toml
  --setenv HOME /tmp/home --setenv LANG C.UTF-8 --setenv PATH /opt/lean/bin:/usr/bin:/bin
  --setenv LEAN_NUM_THREADS 1 --setenv LEAN_IMPORT_WORKERS 1 --setenv OMP_NUM_THREADS 1
  --setenv OPENBLAS_NUM_THREADS 1 --setenv GIT_CONFIG_GLOBAL /dev/null --setenv GIT_CONFIG_NOSYSTEM 1)
"${sandbox[@]}" lake build Challenge:literate
"${sandbox[@]}" lake exe verso-html /render/.lake/build/literate /render/html
cmp Challenge.lean "$work/Challenge.lean"
find "$work/html" -name '*.html' -type f -printf '%s %P\n' | head -20
test -n "$(find "$work/html" -name '*.html' -type f -size +100c -print -quit)"
python3 -B - "$work/html" <<'PY'
from html.parser import HTMLParser
import json
from pathlib import Path
import sys
chunks = []
decls = set()
class Reader(HTMLParser):
    def handle_starttag(self, tag, attrs):
        data = dict(attrs)
        binding = data.get("data-binding") or ""
        if data.get("id") and binding.startswith("const-"):
            decls.add(binding.removeprefix("const-"))

    def handle_data(self, data):
        chunks.append(data)
for html in sorted(Path(sys.argv[1]).rglob("*.html")):
    p = Reader()
    p.feed(html.read_text())
    p.close()
text = "".join(chunks)
names = json.loads(Path("comparator.json").read_text())["theorem_names"]
missing = [n for n in names if n not in decls or n.rsplit(".",1)[-1] not in text]
if missing:
    raise SystemExit(f"missing theorem names: {missing}")
print(f"all {len(names)} qualified theorem anchors and displayed names found in rendered HTML")
PY
