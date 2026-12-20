#!/usr/bin/env bash
# Run at the repository root. A previously fetched build/deps is reusable.
set -euo pipefail
cd "$(dirname "$0")/.."
compressed=false
if [[ ${1:-} == --compressed ]]; then
  compressed=true
  shift
fi
mkdir -p build/deps
function checkout_pp_source() {
  local key="$1" repo rev target
  target="build/deps/$key"
  repo=$(python3 -c 'import json,sys;print(json.load(open("sources.json"))[sys.argv[1]]["repo"])' "$key")
  rev=$(python3 -c 'import json,sys;print(json.load(open("sources.json"))[sys.argv[1]]["commit"])' "$key")
  if ! test -d "$target/.git"; then
    git init -q "$target"
    git -C "$target" remote add origin "https://github.com/$repo.git"
  fi
  if ! git -C "$target" cat-file -e "$rev^{commit}" 2>/dev/null; then
    git -C "$target" fetch --depth=1 origin "$rev"
  fi
  git -C "$target" checkout --detach --quiet "$rev"
  git -C "$target" diff --quiet HEAD -- || { echo "modified dependency: $key" >&2; exit 1; }
}
for key in set.mm proof-scaffold metamath-exe; do checkout_pp_source "$key"; done
cc -O2 build/deps/metamath-exe/src/*.c -lm -o build/metamath
PYTHONPATH="$PWD/build/deps/proof-scaffold/src" python3 tools/check.py \
  --base build/deps/set.mm/set.mm --metamath build/metamath "$@"

if [[ $compressed == true ]]; then
  checkout_pp_source compression
  PYTHONPATH="$PWD/build/deps/compression/src" python3 tools/test_compression.py
  PYTHONPATH="$PWD/build/deps/compression/src" python3 tools/compress.py "$@"
fi
