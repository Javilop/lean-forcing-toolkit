#!/usr/bin/env bash
# Run in ForcingToolkit/CTM with Lean 4.37.0-rc1 on PATH.
set -euo pipefail
mkdir -p logs
lean --version | grep -F 'version 4.37.0-rc1'
lake exe cache get
lake build 2>&1 | tee logs/build.txt
if grep -rnwE 'sorry|admit' ForcingToolkitCTM; then echo "sorry/admit found"; exit 1; fi
if grep -rnE '^[[:space:]]*(private[[:space:]]+)?axiom[[:space:]]' ForcingToolkitCTM; then echo "axiom declaration found"; exit 1; fi
lake env lean ci/Axioms.lean 2>&1 | tee logs/axioms.txt
n="$(grep -c '^#print axioms' ci/Axioms.lean)"
# `#print axioms` may wrap its list over several lines; normalise whitespace first.
tr -s ' \n' ' ' < logs/axioms.txt > logs/axioms-flat.txt
test "$(grep -o "depends on axioms: \[propext, Classical.choice, Quot.sound\]" logs/axioms-flat.txt | wc -l)" -eq "$n"
if grep -q sorryAx logs/axioms-flat.txt; then echo "sorryAx found"; exit 1; fi
LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH
leanchecker -v --fresh ForcingToolkitCTM 2>&1 | tee logs/kernel.txt
grep -Fq "replaying ForcingToolkitCTM with --fresh" logs/kernel.txt
echo "Fresh kernel replay completed for ForcingToolkitCTM including imports."
