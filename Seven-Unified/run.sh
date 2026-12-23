#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ ! -f lake-manifest.json ]]; then
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
fi
lake exe cache get $(awk '/^import Mathlib/ {print $2}' Seven/Imports.lean)
lake env bash verify.sh
