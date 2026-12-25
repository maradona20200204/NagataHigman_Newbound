#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .lake/reports
lake exe cache get
lake build Challenge NagataHigman Solution AxiomAudit
lake env lean AxiomAudit.lean 2>&1 | tee .lake/reports/axioms.log
