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

echo "[1/4] Building CNF generator z-gen..."
lake build z-gen

echo "[2/4] Generating symmetry-broken Book Ramsey CNFs and CaDiCaL LRAT proofs..."
mkdir -p examples/book
for spec in "1 1 6 1" "1 2 7 2" "2 2 10 3" "2 3 11 4"; do
  set -- $spec
  m=$1; n=$2; N=$3; p=$4
  cnf="examples/book/br_${m}_${n}_${N}.cnf"
  lrat="examples/book/br_${m}_${n}_${N}.lrat"
  lake exe z-gen book "$m" "$n" "$N" "$p" "$cnf"
  set +e
  "$CADICAL" --lrat --no-binary --no-factor --stabilizeonly "$cnf" "$lrat" > /dev/null 2>&1
  rc=$?
  set -e
  if [ "$rc" -ne 20 ]; then
    echo "Expected UNSAT (exit 20) for R(B_${m}, B_${n}) <= ${N}, got $rc"
    exit 1
  fi
done

echo "[3/4] Packing UNSAT-core filtered 64-step blocks into BookRamseyProofs.lean..."
{
  echo "import ZarankiewiczStep1.BookRamseySAT"
  echo ""
  echo "/-!"
  echo "  # Pure-Kernel Book Ramsey Upper Bound Proofs (Leaps in Bounds Compatible)"
  echo "  Zero \`native_decide\`, default \`maxRecDepth\`; depends only on \`[propext, Classical.choice, Quot.sound]\`."
  echo "-/"
  echo ""
  echo "namespace BookRamseyProofs"
  echo "open BookRamseySAT KernelRUP"
  echo ""
  for spec in "1 1 6 1" "1 2 7 2" "2 2 10 3" "2 3 11 4"; do
    set -- $spec
    m=$1; n=$2; N=$3; p=$4
    python3 scripts/lrat_to_chunks.py "examples/book/br_${m}_${n}_${N}.cnf" "examples/book/br_${m}_${n}_${N}.lrat" "br_${m}_${n}"
    echo "theorem upper_portable_${m}_${n} : UpperPortable ${m} ${n} ${N} :="
    echo "  bookRamseyUpper_of_unsat ${m} ${n} ${N} ${p} br_${m}_${n}_usedMask br_${m}_${n}_blocks (by decide +kernel)"
    echo ""
    echo "#print axioms upper_portable_${m}_${n}"
    echo ""
  done
  echo "end BookRamseyProofs"
} > ZarankiewiczStep1/BookRamseyProofs.lean

echo "[4/4] Building Lean 4 kernel proofs and exporting Leaps in Bounds package..."
lake build
python3 scripts/export_leaps_in_bounds.py
echo "ALL OK: Leaps in Bounds Book Ramsey proofs + Zarankiewicz proofs verified in Lean 4 kernel!"
