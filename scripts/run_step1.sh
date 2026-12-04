#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"
if [ -z "${CADICAL:-}" ]; then
  if command -v cadical >/dev/null 2>&1; then
    CADICAL="cadical"
  else
    CADICAL="/home/antigravity/tools/cadical/build/cadical"
  fi
fi

echo "[1/4] Building z-gen..."
lake build z-gen

echo "[2/4] Generating DIMACS CNF for Z(4, 4, 3, 3) ≤ 13..."
mkdir -p examples
lake exe z-gen 4 4 3 3 13 examples/z_4_4_3_3_14.cnf

echo "[3/4] Running CaDiCaL to produce LRAT certificate..."
set +e
"$CADICAL" --lrat --no-binary examples/z_4_4_3_3_14.cnf examples/z_4_4_3_3_14.lrat > examples/cadical.log 2>&1
rc=$?
set -e
if [ "$rc" -ne 20 ]; then
  echo "Expected UNSAT (exit 20), got $rc"
  cat examples/cadical.log
  exit 1
fi
echo "CaDiCaL proved UNSAT (exit 20). LRAT proof written to examples/z_4_4_3_3_14.lrat"

echo "[4/4] Building Lean 4 proofs (importing LRAT + checking witness)..."
lake build
echo "ALL OK: Z(4, 4, 3, 3) = 13 verified end-to-end in Lean 4."
