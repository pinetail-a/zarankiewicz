import ZarankiewiczStep1.Basic

/-!
  # End-to-End Proof of `Z(4, 4, 3, 3) = 13`

  * **Upper bound** (`Z(4, 4, 3, 3) ≤ 13`): verified from the CaDiCaL LRAT
    refutation `examples/z_4_4_3_3_14.lrat` of `encodeZarankiewiczUpper 4 4 3 3 13`.
  * **Lower bound** (`Z(4, 4, 3, 3) ≥ 13`): verified from the explicit 4×4
    matrix with `false` only at `(0,0), (1,1), (2,2)` (13 `true` entries).
-/

namespace ZarankiewiczStep1.Proofs

open ZarankiewiczStep1

-- Upper bound: import CaDiCaL LRAT refutation into Lean 4 kernel (no native_decide)
lrat_reflect_cnf +kernel z4433_cnf_unsat
  (encodeZarankiewiczUpper 4 4 3 3 13)
  "examples/z_4_4_3_3_14.lrat"

theorem z4433_upper : zarankiewiczUpper 4 4 3 3 13 :=
  upper_of_unsat 4 4 3 3 13 z4433_cnf_unsat

-- Lower bound: explicit 4×4 witness with 13 `true` entries and no `K_{3,3}`
def witness_4_4_3_3 (v : Nat) : Bool :=
  let r := v / 4
  let c := v % 4
  !(r == c && r < 3)

theorem z4433_lower : ∃ f : Nat → Bool, IsZarankiewiczWitness 4 4 3 3 13 f :=
  ⟨witness_4_4_3_3, checkZarankiewiczWitness_spec 4 4 3 3 13 witness_4_4_3_3 (by decide)⟩

/-- Exact Zarankiewicz number `Z(4, 4, 3, 3) = 13`, proved end-to-end in Lean 4. -/
theorem Z_4_4_3_3 : zarankiewiczNumber 4 4 3 3 13 :=
  ⟨z4433_lower, z4433_upper⟩

#print axioms Z_4_4_3_3

end ZarankiewiczStep1.Proofs
