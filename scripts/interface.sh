#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
. "$HOME/.elan/env"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
lake build Solution Challenge
lake env lean -j1 Axioms.lean
mkdir -p .lake/audit
inv=$(mktemp "$PWD/.lake/audit/inventory.XXXXXXXX")
{ echo Solution
  find FCI -type f -name '*.lean' | LC_ALL=C sort | sed 's|/|.|g; s/\.lean$//'
} > "$inv"
lib="$(lean --print-prefix)/lib/lean/libLake_shared"
case "$(uname -s)" in
  Linux) lib+=.so ;;
  Darwin) lib+=.dylib ;;
  *) echo "Unknown Lake dynamic library format" >&2; exit 1 ;;
esac
lake env lean -j1 --load-dynlib="$lib" --run scripts/Interface.lean comparator.json "$inv"
