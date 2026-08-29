#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if grep -R -n -E '\b(sorry|admit|axiom)\b' --include='*.lean' SingularPTQ.lean SingularPTQ; then
  echo 'Forbidden proof placeholder or user axiom found.' >&2
  exit 1
fi
echo 'PASS: no proof placeholders or user axioms in Lean sources.'
