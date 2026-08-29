#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake update
lake exe cache get
lake build
./scripts/check_no_placeholders.sh
lake env lean SingularPTQ.lean
