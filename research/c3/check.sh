#!/bin/bash
# Build every #58 (C3) research probe and audit its axioms. Run from the repository root.
# Usage: bash research/c3/check.sh
set -eu
lake build Probe
lake build
lake build TranscendentalSyntax.BinaryUnifierCorrespondence
# V0Experiment contains a verbatim copy of B2Experiment (same namespace), so the
# two cannot be loaded in one environment: audit them in two groups.
mods=$(ls Probe/*.lean | grep -v B2Experiment | sed 's#/#.#; s#\.lean$##')
lake env lean --run .github/scripts/CheckAxioms.lean $mods
lake env lean --run .github/scripts/CheckAxioms.lean Probe.B2Experiment
