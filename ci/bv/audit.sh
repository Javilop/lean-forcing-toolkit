#!/usr/bin/env bash
# Axiom audit for every declaration of the BV package. Allowed: propext, Classical.choice,
# Quot.sound. Run from ForcingToolkit/BV after `lake build`.
set -euo pipefail
gen=.lake/audit
mkdir -p "$gen" ../../logs
{
  echo "import Lean"
  (cd ../.. && find ForcingToolkit/BV -path '*/.lake' -prune -o -name '*.lean' -print | sort \
    | sed -e 's#\.lean$##' -e 's#/#.#g' -e 's#^#import #')
  cat ../../ci/bv/AuditBody.lean
} > "$gen/AuditAll.lean"
lake env lean "$gen/AuditAll.lean" 2>&1 | tee ../../logs/axioms.txt
