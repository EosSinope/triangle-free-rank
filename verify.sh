#!/usr/bin/env bash
# Run from any directory. Requires Bash and elan.
set -euo pipefail
cd "$(dirname "$0")"

case "${1-}" in
  "")
    # Fetch only the Mathlib imports used here and their transitive dependencies.
    imports=()
    for file in TriangleFreeRank/*.lean; do
      while read -r keyword name rest; do
        if [[ $keyword == import && $name == Mathlib.* ]]; then
          imports+=("$name")
        fi
      done < "$file"
    done
    [[ ${#imports[@]} -gt 0 ]] || { echo "No Mathlib imports found" >&2; exit 1; }
    lake exe cache get "${imports[@]}"
    ;;
  --skip-cache) ;;
  *) echo "Usage: bash verify.sh [--skip-cache]" >&2; exit 2 ;;
esac

lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker -v TriangleFreeRank
