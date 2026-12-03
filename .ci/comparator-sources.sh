#!/usr/bin/env bash
set -euo pipefail

candidate=$1
# The base commit owns the graph, policy and toolchain. Import only the Lean
# files named by that graph and only as regular Git blobs.
git ls-files -z -- Ayxg.lean 'Ayxg/**/*.lean' 'Ayxg/*.lean' |
  while IFS= read -r -d '' source; do
    entry=$(git -C "$candidate" ls-tree HEAD -- "$source")
    if [[ "$entry" != '100644 blob '* && "$entry" != '100755 blob '* ]]; then
      echo "Comparator requires candidate source $source as a regular file" >&2
      exit 1
    fi
    git -C "$candidate" show "HEAD:$source" > "$source"
  done
