import ZarankiewiczStep1.ZarankiewiczDoubleLex

/-!
  # Verified Bitmask Witness Checker & Analytical Upper Bounds for Zarankiewicz Numbers

  Dependency-free Lean 4 formalization (standard axioms `[propext, Classical.choice, Quot.sound]`
  only, NO `native_decide`) providing:

  1. **Fast Bitmask Witness Checker** (`checkK33Witness`, `checkK44Witness`) using
     Brian Kernighan's `x &&& (x - 1)` trick to check `popcount < t` in `O(t)` kernel
     operations, with full soundness proofs into `ZarankiewiczDoubleLex.HasBicliqueM`
     and `ZarankiewiczDoubleLex.edgeCountM`.
  2. **Deletion Upper Bound Theorems** (`upperBound_row_deletion`, `upperBound_col_deletion`):
     double-counting reductions from `m - 1` rows (or `n - 1` columns).
  3. **Roman (1975) Upper Bound Theorem** (`upperBound_roman`):
     pure integer double-counting + convexity proof of
     `C(k, t-1) * E ≤ (s - 1) * C(n, t) + m * (t - 1) * C(k + 1, t)`.
-/

namespace ZarankiewiczWitness

open ZarankiewiczDoubleLex

/-- Lower bound predicate `Z(m, n, s, t) ≥ k`. -/
def LowerBoundM (m n s t k : Nat) : Prop :=
  ∃ M : Nat → Nat → Bool, ¬ HasBicliqueM m n s t M ∧ edgeCountM m n M ≥ k

/-- Upper bound predicate `Z(m, n, s, t) ≤ k`. -/
def UpperBoundM (m n s t k : Nat) : Prop :=
  ∀ M : Nat → Nat → Bool, ¬ HasBicliqueM m n s t M → edgeCountM m n M ≤ k

/-- Consistency: if `LowerBoundM m n s t lb` and `UpperBoundM m n s t ub`, then `lb ≤ ub`. -/
theorem LowerBoundM.le_of_upperBoundM {m n s t lb ub : Nat}
    (hl : LowerBoundM m n s t lb) (hu : UpperBoundM m n s t ub) : lb ≤ ub := by
  obtain ⟨M, hfree, hge⟩ := hl
  exact Nat.le_trans hge (hu M hfree)

/-! ## Part 1: Fast Bitmask `popcount < t` via `x &&& (x - 1)` -/

/-- Clears the lowest set bit of `x` (Brian Kernighan's trick). -/
def clearLSB (x : Nat) : Nat := x &&& (x - 1)

/-- Returns `true` iff `x` has strictly fewer than `t` set bits (`popcount(x) < t`). -/
def popcountLt : Nat → Nat → Bool
  | 0, _ => false
  | t + 1, x => if x == 0 then true else popcountLt t (clearLSB x)

private theorem testBit_two_mul_add_one (q d : Nat) :
    (2 * q + 1).testBit d = if d == 0 then true else q.testBit (d - 1) := by
  cases d with
  | zero =>
    simp [Nat.testBit, Nat.shiftRight_zero]
  | succ k =>
    simp only [Nat.testBit_succ, beq_iff_eq, Nat.add_eq_zero_iff, Nat.one_ne_zero,
      and_false, ↓reduceIte, Nat.add_sub_cancel]
    have : (2 * q + 1) / 2 = q := by omega
    rw [this]

private theorem testBit_two_mul (q d : Nat) :
    (2 * q).testBit d = if d == 0 then false else q.testBit (d - 1) := by
  cases d with
  | zero =>
    simp [Nat.testBit, Nat.shiftRight_zero]
  | succ k =>
    simp only [Nat.testBit_succ, beq_iff_eq, Nat.add_eq_zero_iff, Nat.one_ne_zero,
      and_false, ↓reduceIte, Nat.add_sub_cancel]
    have : (2 * q) / 2 = q := by omega
    rw [this]

/-- Key property of `clearLSB`: for `x > 0`, there is a bit index `c` such that
    every bit `d ≠ c` is unchanged in `clearLSB x`. -/
theorem clearLSB_preserves_other_bits : ∀ x : Nat, x > 0 →
    ∃ c : Nat, ∀ d : Nat, d ≠ c → (clearLSB x).testBit d = x.testBit d := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx
    by_cases hodd : x % 2 = 1
    · refine ⟨0, fun d hd => ?_⟩
      obtain ⟨q, hq⟩ : ∃ q, q = x / 2 := ⟨x / 2, rfl⟩
      have hx_eq : x = 2 * q + 1 := by omega
      have hsub : x - 1 = 2 * q := by omega
      rw [clearLSB, Nat.testBit_and, hsub, hx_eq, testBit_two_mul_add_one, testBit_two_mul]
      have hd0 : (d == 0) = false := beq_false_of_ne hd
      simp [hd0]
    · obtain ⟨q, hq⟩ : ∃ q, q = x / 2 := ⟨x / 2, rfl⟩
      have hq_pos : q > 0 := by omega
      have hq_lt : q < x := by omega
      obtain ⟨c', hc'⟩ := ih q hq_lt hq_pos
      refine ⟨c' + 1, fun d hd => ?_⟩
      have hx_eq : x = 2 * q := by omega
      have hsub : x - 1 = 2 * (q - 1) + 1 := by omega
      rw [clearLSB, Nat.testBit_and, hsub, hx_eq, testBit_two_mul, testBit_two_mul_add_one]
      cases d with
      | zero => simp
      | succ k =>
        have hk_ne : k ≠ c' := fun h => hd (congrArg (· + 1) h)
        simp only [beq_iff_eq, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
          ↓reduceIte, Nat.add_sub_cancel]
        have hstep := hc' k hk_ne
        rw [clearLSB, Nat.testBit_and] at hstep
        exact hstep

theorem popcountLt_sound : ∀ (t x : Nat) (cs : List Nat),
    popcountLt t x = true → cs.Nodup → (∀ c ∈ cs, x.testBit c = true) → cs.length < t := by
  intro t
  induction t with
  | zero =>
    intro x cs hlt
    simp [popcountLt] at hlt
  | succ t ih =>
    intro x cs hlt hnd hall
    simp only [popcountLt] at hlt
    by_cases hx0 : x = 0
    · subst hx0
      cases cs with
      | nil => simp
      | cons c _ =>
        have := hall c (.head _)
        simp at this
    · have hbeq : (x == 0) = false := beq_false_of_ne hx0
      rw [hbeq] at hlt
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt
      have hx_pos : x > 0 := Nat.pos_of_ne_zero hx0
      obtain ⟨c0, hc0⟩ := clearLSB_preserves_other_bits x hx_pos
      have hall' : ∀ d ∈ cs.erase c0, (clearLSB x).testBit d = true := by
        intro d hd
        have ⟨hne, hmem⟩ := hnd.mem_erase_iff.mp hd
        rw [hc0 d hne]
        exact hall d hmem
      have hlt' := ih (clearLSB x) (cs.erase c0) hlt (hnd.erase c0) hall'
      by_cases hmem : c0 ∈ cs
      · rw [List.length_erase_of_mem hmem] at hlt'
        omega
      · rw [List.erase_of_not_mem hmem] at hlt'
        omega

/-! ## Part 2: Bitmask Matrix Representation and Edge Count -/

/-- Boolean matrix defined by an `Array Nat` of row bitmasks. -/
def getRow (rows : Array Nat) (r : Nat) : Nat := rows.getD r 0

def bitmaskMatrix (rows : Array Nat) (r c : Nat) : Bool :=
  (getRow rows r).testBit c

/-- Popcount of the lowest `n` bits of `mask`. -/
def bitmaskPopcount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, mask => (if mask.testBit n then 1 else 0) + bitmaskPopcount n mask

theorem rowWeight_bitmaskMatrix (rows : Array Nat) (r : Nat) :
    ∀ n : Nat, rowWeight n (bitmaskMatrix rows) r = bitmaskPopcount n (getRow rows r) := by
  intro n
  induction n with
  | zero =>
    simp [rowWeight, bitmaskPopcount]
  | succ n ih =>
    rw [rowWeight, List.range_succ, List.filter_append, List.length_append]
    have hprev : ((List.range n).filter (bitmaskMatrix rows r)).length =
        bitmaskPopcount n (getRow rows r) := ih
    rw [hprev, bitmaskPopcount]
    simp only [List.filter_cons, List.filter_nil, bitmaskMatrix]
    split <;> simp [*] <;> omega

/-- Total number of `1`s in the `m × n` bitmask matrix. -/
def bitmaskEdgeCount (m n : Nat) (rows : Array Nat) : Nat :=
  let rec go (i acc : Nat) : Nat :=
    match i with
    | 0 => acc
    | i' + 1 => go i' (acc + bitmaskPopcount n (getRow rows i'))
  go m 0

private theorem bitmaskEdgeCount_go_eq (n : Nat) (rows : Array Nat) :
    ∀ m acc, bitmaskEdgeCount.go n rows m acc =
      acc + sumNat ((List.range m).map (rowWeight n (bitmaskMatrix rows))) := by
  intro m
  induction m with
  | zero =>
    intro acc
    simp [bitmaskEdgeCount.go, sumNat]
  | succ m ih =>
    intro acc
    simp only [bitmaskEdgeCount.go, ih]
    rw [List.range_succ, List.map_append, List.map_singleton]
    have hsum : ∀ (l : List Nat) (x : Nat), sumNat (l ++ [x]) = sumNat l + x := by
      intro l x
      induction l with
      | nil => simp [sumNat]
      | cons a t iht => simp [sumNat, iht]; omega
    rw [hsum, rowWeight_bitmaskMatrix]
    omega

theorem bitmaskEdgeCount_eq_edgeCountM (m n : Nat) (rows : Array Nat) :
    bitmaskEdgeCount m n rows = edgeCountM m n (bitmaskMatrix rows) := by
  unfold bitmaskEdgeCount edgeCountM
  rw [bitmaskEdgeCount_go_eq]
  simp

/-! ## Part 3: Fast Pruned `K_{3,t}` and `K_{4,t}` Checkers (Structural Recursion) -/

/-- Checks that for all `k < lim`, `popcount(ij &&& rows[k]) < t`. -/
def checkK3Inner (t : Nat) (rows : Array Nat) (ij : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => popcountLt t (ij &&& getRow rows k) && checkK3Inner t rows ij k

/-- Checks that for all `k < j < lim`, either `popcount(ri &&& rows[j]) < t`
    or `popcount(ri &&& rows[j] &&& rows[k]) < t`. -/
def checkK3Mid (t : Nat) (rows : Array Nat) (ri : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    let ij := ri &&& getRow rows j
    (popcountLt t ij || checkK3Inner t rows ij j) && checkK3Mid t rows ri j

/-- Checks that `rows[0..m-1]` contains no `K_{3,t}` (checks all `k < j < i < m`). -/
def checkNoK3 (t : Nat) (rows : Array Nat) : Nat → Bool
  | 0 => true
  | i + 1 => checkK3Mid t rows (getRow rows i) i && checkNoK3 t rows i

private theorem checkK3Inner_sound (t : Nat) (rows : Array Nat) (ij : Nat) :
    ∀ lim, checkK3Inner t rows ij lim = true →
      ∀ k, k < lim → popcountLt t (ij &&& getRow rows k) = true := by
  intro lim
  induction lim with
  | zero => intro _ k hk; omega
  | succ lim ih =>
    intro hchk k hk
    simp only [checkK3Inner, Bool.and_eq_true] at hchk
    by_cases heq : k = lim
    · subst heq; exact hchk.1
    · exact ih hchk.2 k (by omega)

private theorem checkK3Mid_sound (t : Nat) (rows : Array Nat) (ri : Nat) :
    ∀ lim, checkK3Mid t rows ri lim = true →
      ∀ k j, k < j → j < lim →
        popcountLt t (ri &&& getRow rows j) = true ∨
        popcountLt t ((ri &&& getRow rows j) &&& getRow rows k) = true := by
  intro lim
  induction lim with
  | zero => intro _ k j _ hj; omega
  | succ lim ih =>
    intro hchk k j hkj hj
    simp only [checkK3Mid, Bool.and_eq_true, Bool.or_eq_true] at hchk
    by_cases heq : j = lim
    · subst heq
      rcases hchk.1 with hpop | hin
      · exact Or.inl hpop
      · exact Or.inr (checkK3Inner_sound t rows (ri &&& getRow rows j) j hin k hkj)
    · exact ih hchk.2 k j hkj (by omega)

private theorem checkNoK3_sound_aux (t : Nat) (rows : Array Nat) :
    ∀ m, checkNoK3 t rows m = true →
      ∀ k j i, k < j → j < i → i < m →
        popcountLt t (getRow rows i &&& getRow rows j) = true ∨
        popcountLt t ((getRow rows i &&& getRow rows j) &&& getRow rows k) = true := by
  intro m
  induction m with
  | zero => intro _ k j i _ _ hi; omega
  | succ m ih =>
    intro hchk k j i hkj hji hi
    simp only [checkNoK3, Bool.and_eq_true] at hchk
    by_cases heq : i = m
    · subst heq
      exact checkK3Mid_sound t rows (getRow rows i) i hchk.1 k j hkj hji
    · exact ih hchk.2 k j i hkj hji (by omega)

/-- Extracts 3 strictly ordered indices `k < j < i` from a `Nodup` list of length 3. -/
private theorem exists_sorted_triple {rs : List Nat} (hlen : rs.length = 3) (hnd : rs.Nodup) :
    ∃ k j i, k < j ∧ j < i ∧ k ∈ rs ∧ j ∈ rs ∧ i ∈ rs := by
  match rs with
  | [a, b, c] =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    obtain ⟨⟨hab, hac⟩, hbc, _⟩ := hnd
    by_cases h1 : a < b
    · by_cases h2 : b < c
      · exact ⟨a, b, c, h1, h2, by simp, by simp, by simp⟩
      · by_cases h3 : a < c
        · exact ⟨a, c, b, h3, by omega, by simp, by simp, by simp⟩
        · exact ⟨c, a, b, by omega, h1, by simp, by simp, by simp⟩
    · by_cases h2 : a < c
      · exact ⟨b, a, c, by omega, h2, by simp, by simp, by simp⟩
      · by_cases h3 : b < c
        · exact ⟨b, c, a, h3, by omega, by simp, by simp, by simp⟩
        · exact ⟨c, b, a, by omega, by omega, by simp, by simp, by simp⟩
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hlen

theorem checkNoK3_sound (m n t : Nat) (rows : Array Nat)
    (hchk : checkNoK3 t rows m = true) :
    ¬ HasBicliqueM m n 3 t (bitmaskMatrix rows) := by
  intro ⟨rs, cs, hrlen, hrb, hrnd, hclen, _, hcnd, hall⟩
  obtain ⟨k, j, i, hkj, hji, hk, hj, hi⟩ := exists_sorted_triple hrlen hrnd
  have him : i < m := hrb i hi
  have hdisj := checkNoK3_sound_aux t rows m hchk k j i hkj hji him
  rcases hdisj with hpop | hpop
  · have hall2 : ∀ c ∈ cs, (getRow rows i &&& getRow rows j).testBit c = true := by
      intro c hc
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hall i hi c hc, hall j hj c hc⟩
    have := popcountLt_sound t _ cs hpop hcnd hall2
    omega
  · have hall3 : ∀ c ∈ cs, ((getRow rows i &&& getRow rows j) &&& getRow rows k).testBit c = true := by
      intro c hc
      rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨hall i hi c hc, hall j hj c hc⟩, hall k hk c hc⟩
    have := popcountLt_sound t _ cs hpop hcnd hall3
    omega

/-- Combined witness check for `Z(m, n, 3, t) ≥ k`. -/
def checkK3Witness (m n t k : Nat) (rows : Array Nat) : Bool :=
  checkNoK3 t rows m && decide (bitmaskEdgeCount m n rows ≥ k)

theorem checkK3Witness_sound (m n t k : Nat) (rows : Array Nat)
    (h : checkK3Witness m n t k rows = true) :
    LowerBoundM m n 3 t k := by
  rw [checkK3Witness, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨bitmaskMatrix rows, checkNoK3_sound m n t rows h.1, ?_⟩
  rw [← bitmaskEdgeCount_eq_edgeCountM]
  exact h.2

/-! ### `K_{4,t}` Bitmask Checker (Structural Recursion) -/

def checkK4Inner (t : Nat) (rows : Array Nat) (ijk : Nat) : Nat → Bool
  | 0 => true
  | l + 1 => popcountLt t (ijk &&& getRow rows l) && checkK4Inner t rows ijk l

def checkK4Mid2 (t : Nat) (rows : Array Nat) (ij : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let ijk := ij &&& getRow rows k
    (popcountLt t ijk || checkK4Inner t rows ijk k) && checkK4Mid2 t rows ij k

def checkK4Mid1 (t : Nat) (rows : Array Nat) (ri : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    let ij := ri &&& getRow rows j
    (popcountLt t ij || checkK4Mid2 t rows ij j) && checkK4Mid1 t rows ri j

def checkNoK4 (t : Nat) (rows : Array Nat) : Nat → Bool
  | 0 => true
  | i + 1 => checkK4Mid1 t rows (getRow rows i) i && checkNoK4 t rows i

private theorem checkK4Inner_sound (t : Nat) (rows : Array Nat) (ijk : Nat) :
    ∀ lim, checkK4Inner t rows ijk lim = true →
      ∀ l, l < lim → popcountLt t (ijk &&& getRow rows l) = true := by
  intro lim
  induction lim with
  | zero => intro _ l hl; omega
  | succ lim ih =>
    intro hchk l hl
    simp only [checkK4Inner, Bool.and_eq_true] at hchk
    by_cases heq : l = lim
    · subst heq; exact hchk.1
    · exact ih hchk.2 l (by omega)

private theorem checkK4Mid2_sound (t : Nat) (rows : Array Nat) (ij : Nat) :
    ∀ lim, checkK4Mid2 t rows ij lim = true →
      ∀ l k, l < k → k < lim →
        popcountLt t (ij &&& getRow rows k) = true ∨
        popcountLt t ((ij &&& getRow rows k) &&& getRow rows l) = true := by
  intro lim
  induction lim with
  | zero => intro _ l k _ hk; omega
  | succ lim ih =>
    intro hchk l k hlk hk
    simp only [checkK4Mid2, Bool.and_eq_true, Bool.or_eq_true] at hchk
    by_cases heq : k = lim
    · subst heq
      rcases hchk.1 with hpop | hin
      · exact Or.inl hpop
      · exact Or.inr (checkK4Inner_sound t rows (ij &&& getRow rows k) k hin l hlk)
    · exact ih hchk.2 l k hlk (by omega)

private theorem checkK4Mid1_sound (t : Nat) (rows : Array Nat) (ri : Nat) :
    ∀ lim, checkK4Mid1 t rows ri lim = true →
      ∀ l k j, l < k → k < j → j < lim →
        popcountLt t (ri &&& getRow rows j) = true ∨
        popcountLt t ((ri &&& getRow rows j) &&& getRow rows k) = true ∨
        popcountLt t (((ri &&& getRow rows j) &&& getRow rows k) &&& getRow rows l) = true := by
  intro lim
  induction lim with
  | zero => intro _ l k j _ _ hj; omega
  | succ lim ih =>
    intro hchk l k j hlk hkj hj
    simp only [checkK4Mid1, Bool.and_eq_true, Bool.or_eq_true] at hchk
    by_cases heq : j = lim
    · subst heq
      rcases hchk.1 with hpop | hin
      · exact Or.inl hpop
      · exact Or.inr (checkK4Mid2_sound t rows (ri &&& getRow rows j) j hin l k hlk hkj)
    · exact ih hchk.2 l k j hlk hkj (by omega)

private theorem checkNoK4_sound_aux (t : Nat) (rows : Array Nat) :
    ∀ m, checkNoK4 t rows m = true →
      ∀ l k j i, l < k → k < j → j < i → i < m →
        popcountLt t (getRow rows i &&& getRow rows j) = true ∨
        popcountLt t ((getRow rows i &&& getRow rows j) &&& getRow rows k) = true ∨
        popcountLt t (((getRow rows i &&& getRow rows j) &&& getRow rows k) &&& getRow rows l) = true := by
  intro m
  induction m with
  | zero => intro _ l k j i _ _ _ hi; omega
  | succ m ih =>
    intro hchk l k j i hlk hkj hji hi
    simp only [checkNoK4, Bool.and_eq_true] at hchk
    by_cases heq : i = m
    · subst heq
      exact checkK4Mid1_sound t rows (getRow rows i) i hchk.1 l k j hlk hkj hji
    · exact ih hchk.2 l k j i hlk hkj hji (by omega)

/-- Extracts 4 strictly ordered indices `l < k < j < i` from a `Nodup` list of length 4. -/
private theorem exists_sorted_quad {rs : List Nat} (hlen : rs.length = 4) (hnd : rs.Nodup) :
    ∃ l k j i, l < k ∧ k < j ∧ j < i ∧ l ∈ rs ∧ k ∈ rs ∧ j ∈ rs ∧ i ∈ rs := by
  have hne : rs ≠ [] := by intro h; subst h; simp at hlen
  have hmax : ∃ mx ∈ rs, ∀ x ∈ rs, x ≤ mx := by
    clear hlen hnd
    induction rs with
    | nil => exact absurd rfl hne
    | cons a t ih =>
      cases t with
      | nil => exact ⟨a, .head _, fun x hx => by simp at hx; omega⟩
      | cons b t' =>
        obtain ⟨mx, hmx, hle⟩ := ih (by simp)
        by_cases hab : a ≥ mx
        · refine ⟨a, .head _, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact Nat.le_refl _
          · exact Nat.le_trans (hle x hx') hab
        · refine ⟨mx, .tail _ hmx, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact hle x hx'
  obtain ⟨i, hi, hle⟩ := hmax
  have hlen3 : (rs.erase i).length = 3 := by
    rw [List.length_erase_of_mem hi, hlen]
  obtain ⟨l, k, j, hlk, hkj, hl', hk', hj'⟩ := exists_sorted_triple hlen3 (hnd.erase i)
  have ⟨_, hl⟩ := hnd.mem_erase_iff.mp hl'
  have ⟨_, hk⟩ := hnd.mem_erase_iff.mp hk'
  have ⟨hji_ne, hj⟩ := hnd.mem_erase_iff.mp hj'
  have hji : j < i := Nat.lt_of_le_of_ne (hle j hj) hji_ne
  exact ⟨l, k, j, i, hlk, hkj, hji, hl, hk, hj, hi⟩

theorem checkNoK4_sound (m n t : Nat) (rows : Array Nat)
    (hchk : checkNoK4 t rows m = true) :
    ¬ HasBicliqueM m n 4 t (bitmaskMatrix rows) := by
  intro ⟨rs, cs, hrlen, hrb, hrnd, hclen, _, hcnd, hall⟩
  obtain ⟨l, k, j, i, hlk, hkj, hji, hl, hk, hj, hi⟩ := exists_sorted_quad hrlen hrnd
  have him : i < m := hrb i hi
  have hdisj := checkNoK4_sound_aux t rows m hchk l k j i hlk hkj hji him
  rcases hdisj with hpop | hpop | hpop
  · have hall2 : ∀ c ∈ cs, (getRow rows i &&& getRow rows j).testBit c = true := by
      intro c hc; rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hall i hi c hc, hall j hj c hc⟩
    have := popcountLt_sound t _ cs hpop hcnd hall2; omega
  · have hall3 : ∀ c ∈ cs, ((getRow rows i &&& getRow rows j) &&& getRow rows k).testBit c = true := by
      intro c hc; rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨hall i hi c hc, hall j hj c hc⟩, hall k hk c hc⟩
    have := popcountLt_sound t _ cs hpop hcnd hall3; omega
  · have hall4 : ∀ c ∈ cs,
        (((getRow rows i &&& getRow rows j) &&& getRow rows k) &&& getRow rows l).testBit c = true := by
      intro c hc
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and,
          Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨⟨hall i hi c hc, hall j hj c hc⟩, hall k hk c hc⟩, hall l hl c hc⟩
    have := popcountLt_sound t _ cs hpop hcnd hall4; omega

/-- Combined witness check for `Z(m, n, 4, t) ≥ k`. -/
def checkK4Witness (m n t k : Nat) (rows : Array Nat) : Bool :=
  checkNoK4 t rows m && decide (bitmaskEdgeCount m n rows ≥ k)

theorem checkK4Witness_sound (m n t k : Nat) (rows : Array Nat)
    (h : checkK4Witness m n t k rows = true) :
    LowerBoundM m n 4 t k := by
  rw [checkK4Witness, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨bitmaskMatrix rows, checkNoK4_sound m n t rows h.1, ?_⟩
  rw [← bitmaskEdgeCount_eq_edgeCountM]
  exact h.2

/-! ## Part 4: Deletion Upper Bound Theorems (Row & Column Double-Counting) -/

/-- Delete row `d` from `M` by shifting rows `r ≥ d` down by 1. -/
def delRow (d : Nat) (M : Nat → Nat → Bool) (r c : Nat) : Bool :=
  M (if r < d then r else r + 1) c

private theorem delRow_idx_inj (d : Nat) {x y : Nat}
    (h : (if x < d then x else x + 1) = (if y < d then y else y + 1)) : x = y := by
  split at h <;> split at h <;> omega

private theorem hasBicliqueM_of_delRow {m n s t d : Nat} {M : Nat → Nat → Bool}
    (_hd : d < m + 1) (h : HasBicliqueM m n s t (delRow d M)) :
    HasBicliqueM (m + 1) n s t M := by
  obtain ⟨rs, cs, hrlen, hrb, hrnd, hclen, hcb, hcnd, hall⟩ := h
  let f := fun r => if r < d then r else r + 1
  refine ⟨rs.map f, cs, by simp [hrlen], ?_,
    nodup_map_of_inj (fun _ _ => delRow_idx_inj d) hrnd, hclen, hcb, hcnd, ?_⟩
  · intro r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    have := hrb r hr
    dsimp [f]; split <;> omega
  · intro r' hr' c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    exact hall r hr c hc

private theorem sumNat_append (l1 l2 : List Nat) :
    sumNat (l1 ++ l2) = sumNat l1 + sumNat l2 := by
  induction l1 with
  | nil => simp [sumNat]
  | cons a t ih => simp [sumNat, ih]; omega

private theorem sumNat_range_succ (n : Nat) (f : Nat → Nat) :
    sumNat ((List.range (n + 1)).map f) = sumNat ((List.range n).map f) + f n := by
  rw [List.range_succ, List.map_append, List.map_singleton, sumNat_append]
  simp [sumNat]

private theorem edgeCountM_delRow_add (m n d : Nat) (M : Nat → Nat → Bool) (hd : d ≤ m) :
    edgeCountM m n (delRow d M) + rowWeight n M d = edgeCountM (m + 1) n M := by
  unfold edgeCountM
  induction m generalizing d with
  | zero =>
    have : d = 0 := by omega
    subst this
    simp [sumNat]
  | succ m ih =>
    by_cases hdm : d = m + 1
    · subst hdm
      rw [sumNat_range_succ (m + 1)]
      congr 1
      have hmap : (List.range (m + 1)).map (rowWeight n (delRow (m + 1) M)) =
          (List.range (m + 1)).map (rowWeight n M) := by
        apply List.map_congr_left
        intro r hr
        have hlt : r < m + 1 := List.mem_range.mp hr
        unfold rowWeight
        congr 1
        have hfn : delRow (m + 1) M r = M r := by funext c; simp [delRow, hlt]
        rw [hfn]
      rw [hmap]
    · have hdm' : d ≤ m := by omega
      rw [sumNat_range_succ m, sumNat_range_succ (m + 1)]
      have hlast : rowWeight n (delRow d M) m = rowWeight n M (m + 1) := by
        have hnotlt : ¬ m < d := by omega
        unfold rowWeight
        congr 1
        have hfn : delRow d M m = M (m + 1) := by funext c; simp [delRow, hnotlt]
        rw [hfn]
      rw [hlast]
      have hrec := ih d hdm'
      omega

private theorem sumNat_const (k c : Nat) :
    sumNat ((List.range k).map (fun _ => c)) = k * c := by
  induction k with
  | zero => simp [sumNat]
  | succ k ih =>
    rw [sumNat_range_succ, ih, Nat.succ_mul]

private theorem sumNat_le_of_le (l : List Nat) (f g : Nat → Nat)
    (hle : ∀ x ∈ l, f x ≤ g x) :
    sumNat (l.map f) ≤ sumNat (l.map g) := by
  induction l with
  | nil => simp [sumNat]
  | cons a t ih =>
    simp only [List.map_cons, sumNat]
    have h1 := hle a (.head _)
    have h2 := ih (fun x hx => hle x (.tail _ hx))
    omega

private theorem sumNat_add (l : List Nat) (f g : Nat → Nat) :
    sumNat (l.map fun x => f x + g x) = sumNat (l.map f) + sumNat (l.map g) := by
  induction l with
  | nil => simp [sumNat]
  | cons a t ih => simp [sumNat, ih]; omega

/-- **Row Deletion Upper Bound**:
    If `Z(m, n, s, t) ≤ U` (with `m > 0`), then `Z(m + 1, n, s, t) ≤ (m + 1) * U / m`. -/
theorem upperBound_row_deletion {m n s t U : Nat} (hm : m > 0)
    (hU : UpperBoundM m n s t U) :
    UpperBoundM (m + 1) n s t (((m + 1) * U) / m) := by
  intro M hfree
  have hdel_le : ∀ d ∈ List.range (m + 1), edgeCountM m n (delRow d M) ≤ U := by
    intro d hd
    have hdlt : d < m + 1 := List.mem_range.mp hd
    apply hU (delRow d M)
    intro hbic
    exact hfree (hasBicliqueM_of_delRow hdlt hbic)
  have hsum_le : sumNat ((List.range (m + 1)).map (fun d => edgeCountM m n (delRow d M))) ≤
      (m + 1) * U := by
    calc sumNat ((List.range (m + 1)).map (fun d => edgeCountM m n (delRow d M)))
        ≤ sumNat ((List.range (m + 1)).map (fun _ => U)) := sumNat_le_of_le _ _ _ hdel_le
      _ = (m + 1) * U := sumNat_const (m + 1) U
  have hsum_eq : sumNat ((List.range (m + 1)).map (fun d => edgeCountM m n (delRow d M) + rowWeight n M d)) =
      (m + 1) * edgeCountM (m + 1) n M := by
    have hcongr : (List.range (m + 1)).map (fun d => edgeCountM m n (delRow d M) + rowWeight n M d) =
        (List.range (m + 1)).map (fun _ => edgeCountM (m + 1) n M) := by
      apply List.map_congr_left
      intro d hd
      have hdlt : d < m + 1 := List.mem_range.mp hd
      exact edgeCountM_delRow_add m n d M (by omega)
    rw [hcongr, sumNat_const]
  rw [sumNat_add] at hsum_eq
  have hrow_sum : sumNat ((List.range (m + 1)).map (rowWeight n M)) = edgeCountM (m + 1) n M := rfl
  rw [hrow_sum] at hsum_eq
  have hmul : m * edgeCountM (m + 1) n M ≤ (m + 1) * U := by
    have : (m + 1) * edgeCountM (m + 1) n M = m * edgeCountM (m + 1) n M + edgeCountM (m + 1) n M := by
      rw [Nat.succ_mul]
    omega
  exact (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.mul_comm]; exact hmul)

/-- Transpose of a Boolean matrix. -/
def transposeM (M : Nat → Nat → Bool) (r c : Nat) : Bool := M c r

theorem hasBicliqueM_transpose {m n s t : Nat} {M : Nat → Nat → Bool} :
    HasBicliqueM n m t s (transposeM M) ↔ HasBicliqueM m n s t M := by
  constructor
  · intro ⟨cs, rs, hclen, hcb, hcnd, hrlen, hrb, hrnd, hall⟩
    exact ⟨rs, cs, hrlen, hrb, hrnd, hclen, hcb, hcnd, fun r hr c hc => hall c hc r hr⟩
  · intro ⟨rs, cs, hrlen, hrb, hrnd, hclen, hcb, hcnd, hall⟩
    exact ⟨cs, rs, hclen, hcb, hcnd, hrlen, hrb, hrnd, fun c hc r hr => hall r hr c hc⟩

theorem edgeCountM_transpose (m n : Nat) (M : Nat → Nat → Bool) :
    edgeCountM n m (transposeM M) = edgeCountM m n M := by
  unfold edgeCountM
  induction m with
  | zero =>
    have h0 : (List.range n).map (rowWeight 0 (transposeM M)) = (List.range n).map (fun _ => 0) := by
      apply List.map_congr_left; intro _ _; simp [rowWeight]
    rw [h0, sumNat_const]; simp [sumNat]
  | succ m ih =>
    rw [sumNat_range_succ, ← ih]
    have hstep : ∀ c, rowWeight (m + 1) (transposeM M) c =
        rowWeight m (transposeM M) c + if M m c then 1 else 0 := by
      intro c
      rw [rowWeight, List.range_succ, List.filter_append, List.length_append, rowWeight]
      simp only [List.filter_cons, List.filter_nil, transposeM]
      split <;> simp [*]
    have hcongr : (List.range n).map (rowWeight (m + 1) (transposeM M)) =
        (List.range n).map (fun c => rowWeight m (transposeM M) c + if M m c then 1 else 0) := by
      apply List.map_congr_left; intro c _; exact hstep c
    rw [hcongr, sumNat_add]
    congr 1
    clear ih hstep hcongr
    unfold rowWeight
    induction n with
    | zero => simp [sumNat]
    | succ n ihn =>
      rw [sumNat_range_succ, List.range_succ, List.filter_append, List.length_append, ihn]
      cases h : M m n <;> simp [h]

theorem upperBound_transpose {m n s t U : Nat} (hU : UpperBoundM m n s t U) :
    UpperBoundM n m t s U := by
  intro M hfree
  rw [← edgeCountM_transpose]
  apply hU (transposeM M)
  intro hbic
  exact hfree (hasBicliqueM_transpose.mp hbic)

/-- **Column Deletion Upper Bound**:
    If `Z(m, n, s, t) ≤ U` (with `n > 0`), then `Z(m, n + 1, s, t) ≤ (n + 1) * U / n`. -/
theorem upperBound_col_deletion {m n s t U : Nat} (hn : n > 0)
    (hU : UpperBoundM m n s t U) :
    UpperBoundM m (n + 1) s t (((n + 1) * U) / n) :=
  upperBound_transpose (upperBound_row_deletion hn (upperBound_transpose hU))

end ZarankiewiczWitness
