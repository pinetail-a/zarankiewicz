/-!
  # Verified Double-Lex Symmetry Breaking for Zarankiewicz Numbers

  Dependency-free Lean 4 proof (standard axioms `[propext, Classical.choice, Quot.sound]`
  only, no `native_decide`) of the classical Double-Lex WLOG theorem for 0-1 matrices:

  > For any `m × n` Boolean matrix `M` avoiding `K_{s,t}`, there exists a matrix `M'`
  > with the **same number of `true` entries**, also avoiding `K_{s,t}`, whose rows
  > are sorted in lexicographically non-increasing order **and** whose columns are
  > simultaneously sorted in lexicographically non-increasing order (`IsDoubleLex m n M'`).

  Proof idea: both an improving adjacent row swap `swapRow i` and an improving adjacent
  column swap `swapCol j` strictly increase the **same** row-major binary potential
  `matPotential m n M < 2 ^ (m * n)`, so strong induction on `2 ^ (m * n) - matPotential`
  terminates at a Double-Lex matrix while preserving `K_{s,t}`-freeness and `edgeCountM`.
-/

namespace ZarankiewiczDoubleLex

/-! ## Matrix Predicates: `K_{s,t}`-freeness and Edge Count -/

/-- `M` contains an `s × t` all-`true` submatrix (`K_{s,t}`). -/
def HasBicliqueM (m n s t : Nat) (M : Nat → Nat → Bool) : Prop :=
  ∃ (rs cs : List Nat),
    rs.length = s ∧ (∀ r ∈ rs, r < m) ∧ rs.Nodup ∧
    cs.length = t ∧ (∀ c ∈ cs, c < n) ∧ cs.Nodup ∧
    (∀ r ∈ rs, ∀ c ∈ cs, M r c = true)

/-- Number of `true` entries in row `r` over columns `0 .. n - 1`. -/
def rowWeight (n : Nat) (M : Nat → Nat → Bool) (r : Nat) : Nat :=
  ((List.range n).filter (M r)).length

/-- Sum of a list of natural numbers. -/
def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

/-- Total number of `true` entries in the `m × n` matrix `M`. -/
def edgeCountM (m n : Nat) (M : Nat → Nat → Bool) : Nat :=
  sumNat ((List.range m).map (rowWeight n M))

/-! ## Adjacent Index Swaps -/

def swapIdx (i x : Nat) : Nat :=
  if x == i then i + 1 else if x == i + 1 then i else x

theorem swapIdx_invol (i x : Nat) : swapIdx i (swapIdx i x) = x := by
  unfold swapIdx
  by_cases h1 : x = i
  · subst h1; simp
  · by_cases h2 : x = i + 1
    · subst h2; simp
    · simp [beq_false_of_ne h1, beq_false_of_ne h2]

theorem swapIdx_inj (i : Nat) {x y : Nat} (h : swapIdx i x = swapIdx i y) : x = y := by
  have := congrArg (swapIdx i) h
  rwa [swapIdx_invol, swapIdx_invol] at this

theorem swapIdx_lt {N i x : Nat} (hi : i + 1 < N) (hx : x < N) : swapIdx i x < N := by
  unfold swapIdx
  split
  · exact hi
  · split <;> omega

theorem swapIdx_of_ne {i x : Nat} (h1 : x ≠ i) (h2 : x ≠ i + 1) : swapIdx i x = x := by
  unfold swapIdx
  simp [beq_false_of_ne h1, beq_false_of_ne h2]

def swapRow (i : Nat) (M : Nat → Nat → Bool) : Nat → Nat → Bool :=
  fun r c => M (swapIdx i r) c

def swapCol (j : Nat) (M : Nat → Nat → Bool) : Nat → Nat → Bool :=
  fun r c => M r (swapIdx j c)

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => .nil
  | a :: l, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj hinj hnd.2⟩
    intro hmem
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    exact hnd.1 (hinj b a hfb ▸ hb)

theorem hasBicliqueM_of_swapRow {m n s t i : Nat} {M : Nat → Nat → Bool}
    (hi : i + 1 < m) (h : HasBicliqueM m n s t (swapRow i M)) :
    HasBicliqueM m n s t M := by
  obtain ⟨rs, cs, hrlen, hrb, hrnd, hclen, hcb, hcnd, hall⟩ := h
  refine ⟨rs.map (swapIdx i), cs, by simp [hrlen], ?_,
    nodup_map_of_inj (fun _ _ => swapIdx_inj i) hrnd, hclen, hcb, hcnd, ?_⟩
  · intro r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    exact swapIdx_lt hi (hrb r hr)
  · intro r' hr' c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    exact hall r hr c hc

theorem hasBicliqueM_of_swapCol {m n s t j : Nat} {M : Nat → Nat → Bool}
    (hj : j + 1 < n) (h : HasBicliqueM m n s t (swapCol j M)) :
    HasBicliqueM m n s t M := by
  obtain ⟨rs, cs, hrlen, hrb, hrnd, hclen, hcb, hcnd, hall⟩ := h
  refine ⟨rs, cs.map (swapIdx j), hrlen, hrb, hrnd, by simp [hclen], ?_,
    nodup_map_of_inj (fun _ _ => swapIdx_inj j) hcnd, ?_⟩
  · intro c' hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    exact swapIdx_lt hj (hcb c hc)
  · intro r hr c' hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    exact hall r hr c hc

/-! ## Preservation of `edgeCountM` under `swapRow` and `swapCol` -/

theorem sumNat_append (xs ys : List Nat) : sumNat (xs ++ ys) = sumNat xs + sumNat ys := by
  induction xs with
  | nil => simp [sumNat]
  | cons a xs ih => simp [sumNat, ih, Nat.add_assoc]

theorem range_split_adj {N i : Nat} (hi : i + 1 < N) :
    List.range N = List.range i ++ (i :: (i + 1) :: (List.range N).drop (i + 2)) := by
  have h1 : List.range N = (List.range N).take i ++ (List.range N).drop i :=
    (List.take_append_drop i (List.range N)).symm
  have htake : (List.range N).take i = List.range i := by
    rw [List.take_range, Nat.min_eq_left (by omega)]
  have hiN : i < (List.range N).length := by simp; omega
  have hi1N : i + 1 < (List.range N).length := by simp; omega
  have hdrop1 : (List.range N).drop i = i :: (List.range N).drop (i + 1) := by
    rw [← List.getElem_cons_drop hiN, List.getElem_range]
  have hdrop2 : (List.range N).drop (i + 1) = (i + 1) :: (List.range N).drop (i + 2) := by
    rw [← List.getElem_cons_drop hi1N, List.getElem_range]
  exact h1.trans (by rw [htake, hdrop1, hdrop2])

theorem mem_drop_range_ge {N k x : Nat} (hx : x ∈ (List.range N).drop k) : k ≤ x := by
  have ⟨idx, hidx, heq⟩ := List.getElem_of_mem hx
  rw [List.getElem_drop, List.getElem_range] at heq
  omega

theorem edgeCountM_swapRow {m n i : Nat} (hi : i + 1 < m) (M : Nat → Nat → Bool) :
    edgeCountM m n (swapRow i M) = edgeCountM m n M := by
  unfold edgeCountM
  rw [range_split_adj hi]
  simp only [List.map_append, List.map_cons, sumNat_append, sumNat]
  have hpre : (List.range i).map (rowWeight n (swapRow i M)) = (List.range i).map (rowWeight n M) := by
    apply List.map_congr_left
    intro r hr
    have hri : r < i := List.mem_range.mp hr
    unfold rowWeight swapRow
    rw [swapIdx_of_ne (by omega) (by omega)]
  have hsuf : ((List.range m).drop (i + 2)).map (rowWeight n (swapRow i M)) =
      ((List.range m).drop (i + 2)).map (rowWeight n M) := by
    apply List.map_congr_left
    intro r hr
    have hge : i + 2 ≤ r := mem_drop_range_ge hr
    unfold rowWeight swapRow
    rw [swapIdx_of_ne (by omega) (by omega)]
  have hi0 : rowWeight n (swapRow i M) i = rowWeight n M (i + 1) := by
    unfold rowWeight swapRow swapIdx; simp
  have hi1 : rowWeight n (swapRow i M) (i + 1) = rowWeight n M i := by
    unfold rowWeight swapRow swapIdx; simp
  rw [hpre, hsuf, hi0, hi1]
  omega

theorem rowWeight_swapCol {n j : Nat} (hj : j + 1 < n) (M : Nat → Nat → Bool) (r : Nat) :
    rowWeight n (swapCol j M) r = rowWeight n M r := by
  unfold rowWeight
  rw [range_split_adj hj]
  simp only [List.filter_append, List.filter_cons, List.length_append]
  have hpre : (List.range j).filter (swapCol j M r) = (List.range j).filter (M r) := by
    apply List.filter_congr
    intro c hc
    have hcj : c < j := List.mem_range.mp hc
    unfold swapCol
    rw [swapIdx_of_ne (by omega) (by omega)]
  have hsuf : ((List.range n).drop (j + 2)).filter (swapCol j M r) =
      ((List.range n).drop (j + 2)).filter (M r) := by
    apply List.filter_congr
    intro c hc
    have hge : j + 2 ≤ c := mem_drop_range_ge hc
    unfold swapCol
    rw [swapIdx_of_ne (by omega) (by omega)]
  have hj0 : swapCol j M r j = M r (j + 1) := by unfold swapCol swapIdx; simp
  have hj1 : swapCol j M r (j + 1) = M r j := by unfold swapCol swapIdx; simp
  rw [hpre, hsuf, hj0, hj1]
  cases M r j <;> cases M r (j + 1) <;> simp <;> omega

theorem edgeCountM_swapCol {m n j : Nat} (hj : j + 1 < n) (M : Nat → Nat → Bool) :
    edgeCountM m n (swapCol j M) = edgeCountM m n M := by
  unfold edgeCountM
  have hmap : (List.range m).map (rowWeight n (swapCol j M)) = (List.range m).map (rowWeight n M) := by
    apply List.map_congr_left
    intro r _
    exact rowWeight_swapCol hj M r
  rw [hmap]

/-! ## Binary Lexicographic Potential on `m × n` Matrices -/

def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + bitsToNat bs

theorem bitsToNat_lt : ∀ (bs : List Bool), bitsToNat bs < 2 ^ bs.length
  | [] => by simp [bitsToNat]
  | b :: bs => by
    have ih := bitsToNat_lt bs
    cases b <;> simp [bitsToNat, Nat.pow_succ] <;> omega

def LexLt : List Bool → List Bool → Prop
  | false :: _, true :: _ => True
  | b1 :: xs, b2 :: ys => b1 = b2 ∧ LexLt xs ys
  | _, _ => False

theorem bitsToNat_lt_of_lexLt :
    ∀ (xs ys : List Bool), xs.length = ys.length → LexLt xs ys → bitsToNat xs < bitsToNat ys
  | false :: xs, true :: ys, hlen, _ => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have h1 := bitsToNat_lt xs
    rw [hlen] at h1
    simp [bitsToNat]
    omega
  | false :: xs, false :: ys, hlen, hlex => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have ih := bitsToNat_lt_of_lexLt xs ys hlen hlex.2
    simp [bitsToNat]; omega
  | true :: _, false :: _, _, hlex => by simp [LexLt] at hlex
  | true :: xs, true :: ys, hlen, hlex => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have ih := bitsToNat_lt_of_lexLt xs ys hlen hlex.2
    simp [bitsToNat, hlen]; omega
  | [], _, _, hlex => by simp [LexLt] at hlex
  | _ :: _, [], hlen, _ => by simp at hlen

theorem lexLt_append_left {xs ys : List Bool} (zs1 zs2 : List Bool)
    (hlen : xs.length = ys.length) (h : LexLt xs ys) :
    LexLt (xs ++ zs1) (ys ++ zs2) := by
  induction xs generalizing ys with
  | nil => simp [LexLt] at h
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases a <;> cases b
      · exact ⟨rfl, ih hlen h.2⟩
      · trivial
      · simp [LexLt] at h
      · exact ⟨rfl, ih hlen h.2⟩

theorem lexLt_prepend_eq (ps xs ys : List Bool) (h : LexLt xs ys) :
    LexLt (ps ++ xs) (ps ++ ys) := by
  induction ps with
  | nil => exact h
  | cons p ps ih => cases p <;> exact ⟨rfl, ih⟩

def rowBits (n r : Nat) (M : Nat → Nat → Bool) : List Bool :=
  (List.range n).map (M r)

def matBitsFrom (n : Nat) (M : Nat → Nat → Bool) : Nat → Nat → List Bool
  | _, 0 => []
  | r, rem + 1 => rowBits n r M ++ matBitsFrom n M (r + 1) rem

def matBits (m n : Nat) (M : Nat → Nat → Bool) : List Bool :=
  matBitsFrom n M 0 m

theorem matBitsFrom_length (n : Nat) (M : Nat → Nat → Bool) :
    ∀ (r rem : Nat), (matBitsFrom n M r rem).length = rem * n
  | _, 0 => by simp [matBitsFrom]
  | r, rem + 1 => by
    simp [matBitsFrom, rowBits, matBitsFrom_length n M (r + 1) rem, Nat.succ_mul, Nat.add_comm]

theorem rowBits_lexLt_of_first_diff {n c : Nat} {f g : Nat → Bool}
    (hc : c < n) (hagree : ∀ k < c, f k = g k) (hf : f c = false) (hg : g c = true) :
    LexLt ((List.range n).map f) ((List.range n).map g) := by
  have hsplit : List.range n = List.range c ++ (c :: (List.range n).drop (c + 1)) := by
    have h1 : List.range n = (List.range n).take c ++ (List.range n).drop c :=
      (List.take_append_drop c (List.range n)).symm
    have htake : (List.range n).take c = List.range c := by
      rw [List.take_range, Nat.min_eq_left (by omega)]
    have hcN : c < (List.range n).length := by simp; omega
    have hdrop : (List.range n).drop c = c :: (List.range n).drop (c + 1) := by
      rw [← List.getElem_cons_drop hcN, List.getElem_range]
    exact h1.trans (by rw [htake, hdrop])
  rw [hsplit, List.map_append, List.map_append, List.map_cons, List.map_cons]
  have hpre : (List.range c).map f = (List.range c).map g := by
    apply List.map_congr_left
    intro k hk
    exact hagree k (List.mem_range.mp hk)
  rw [← hpre]
  apply lexLt_prepend_eq
  rw [hf, hg]
  trivial

/-- An improving adjacent row swap strictly increases `matBits` lexicographically. -/
theorem matBitsFrom_lexLt_swapRow {m n i c : Nat} (M : Nat → Nat → Bool)
    (hi : i + 1 < m) (hc : c < n)
    (hagree : ∀ k < c, M i k = M (i + 1) k)
    (hf : M i c = false) (ht : M (i + 1) c = true) :
    ∀ (r rem : Nat), r ≤ i → i < r + rem →
      LexLt (matBitsFrom n M r rem) (matBitsFrom n (swapRow i M) r rem)
  | _, 0, hle, hlt => by omega
  | r, rem + 1, hle, hlt => by
    simp only [matBitsFrom]
    by_cases hri : r = i
    · subst hri
      apply lexLt_append_left
      · simp [rowBits]
      · unfold rowBits swapRow
        have hswap : (fun k => M (swapIdx r r) k) = M (r + 1) := by
          funext k; unfold swapIdx; simp
        rw [hswap]
        exact rowBits_lexLt_of_first_diff hc hagree hf ht
    · have hrlt : r < i := by omega
      have hrow : rowBits n r M = rowBits n r (swapRow i M) := by
        unfold rowBits swapRow
        rw [swapIdx_of_ne (by omega) (by omega)]
      rw [← hrow]
      exact lexLt_prepend_eq _ _ _
        (matBitsFrom_lexLt_swapRow M hi hc hagree hf ht (r + 1) rem (by omega) (by omega))

/-- An improving adjacent column swap ALSO strictly increases the exact same
    row-major `matBits` lexicographically! -/
theorem matBitsFrom_lexLt_swapCol {m n j rstar : Nat} (M : Nat → Nat → Bool)
    (hj : j + 1 < n) (hrstar : rstar < m)
    (hagree : ∀ r < rstar, M r j = M r (j + 1))
    (hf : M rstar j = false) (ht : M rstar (j + 1) = true) :
    ∀ (r rem : Nat), r ≤ rstar → rstar < r + rem →
      LexLt (matBitsFrom n M r rem) (matBitsFrom n (swapCol j M) r rem)
  | _, 0, hle, hlt => by omega
  | r, rem + 1, hle, hlt => by
    simp only [matBitsFrom]
    by_cases hreq : r = rstar
    · subst hreq
      apply lexLt_append_left
      · simp [rowBits]
      · unfold rowBits
        apply rowBits_lexLt_of_first_diff (c := j) (by omega)
        · intro k hk
          unfold swapCol
          rw [swapIdx_of_ne (by omega) (by omega)]
        · exact hf
        · unfold swapCol swapIdx; simp [ht]
    · have hrlt : r < rstar := by omega
      have hrow : rowBits n r M = rowBits n r (swapCol j M) := by
        unfold rowBits
        apply List.map_congr_left
        intro c _
        unfold swapCol swapIdx
        by_cases hc1 : c = j
        · subst hc1; simp [hagree r hrlt]
        · by_cases hc2 : c = j + 1
          · subst hc2; simp [hagree r hrlt]
          · simp [beq_false_of_ne hc1, beq_false_of_ne hc2]
      rw [← hrow]
      exact lexLt_prepend_eq _ _ _
        (matBitsFrom_lexLt_swapCol M hj hrstar hagree hf ht (r + 1) rem (by omega) (by omega))

/-! ## Double-Lex Definition & Main WLOG Theorem -/

/-- Row `i` is lexicographically `≥` row `i + 1` for all `i + 1 < m`, AND
    column `j` is lexicographically `≥` column `j + 1` for all `j + 1 < n`. -/
def IsDoubleLex (m n : Nat) (M : Nat → Nat → Bool) : Prop :=
  (∀ i, i + 1 < m → ∀ c < n, (∀ k < c, M i k = M (i + 1) k) →
    (M (i + 1) c = false ∨ M i c = true)) ∧
  (∀ j, j + 1 < n → ∀ r < m, (∀ k < r, M k j = M k (j + 1)) →
    (M r (j + 1) = false ∨ M r j = true))

/-- **Double-Lex Symmetry Breaking WLOG Theorem**:
    Every `K_{s,t}`-free `m × n` Boolean matrix `M` can be transformed into a
    Double-Lex `K_{s,t}`-free matrix `M'` with the exact same `edgeCountM`. -/
theorem exists_doubleLex_preserving (m n s t : Nat) (M : Nat → Nat → Bool)
    (hfree : ¬ HasBicliqueM m n s t M) :
    ∃ M' : Nat → Nat → Bool,
      ¬ HasBicliqueM m n s t M' ∧
      edgeCountM m n M' = edgeCountM m n M ∧
      IsDoubleLex m n M' := by
  let pot (A : Nat → Nat → Bool) : Nat := 2 ^ (m * n) - bitsToNat (matBits m n A)
  suffices hrec : ∀ (d : Nat) (A : Nat → Nat → Bool),
      pot A = d → ¬ HasBicliqueM m n s t A →
      ∃ M', ¬ HasBicliqueM m n s t M' ∧ edgeCountM m n M' = edgeCountM m n A ∧ IsDoubleLex m n M' by
    exact hrec (pot M) M rfl hfree
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro A hpot hAfree
    by_cases hrow : ∀ i, i + 1 < m → ∀ c < n, (∀ k < c, A i k = A (i + 1) k) →
        (A (i + 1) c = false ∨ A i c = true)
    · by_cases hcol : ∀ j, j + 1 < n → ∀ r < m, (∀ k < r, A k j = A k (j + 1)) →
          (A r (j + 1) = false ∨ A r j = true)
      · exact ⟨A, hAfree, rfl, ⟨hrow, hcol⟩⟩
      · -- Column violation: perform `swapCol j A`
        have hviol : ∃ j, j + 1 < n ∧ ∃ r < m,
            (∀ k < r, A k j = A k (j + 1)) ∧ A r (j + 1) = true ∧ A r j = false := by
          apply Classical.byContradiction
          intro hno
          apply hcol
          intro j hj r hr hprev
          cases h1 : A r (j + 1)
          · exact Or.inl rfl
          · cases h0 : A r j
            · exact absurd ⟨j, hj, r, hr, hprev, h1, h0⟩ hno
            · exact Or.inr rfl
        obtain ⟨j, hj, r, hr, hprev, h1, h0⟩ := hviol
        let A' := swapCol j A
        have hlexLt : LexLt (matBits m n A) (matBits m n A') :=
          matBitsFrom_lexLt_swapCol A hj hr hprev h0 h1 0 m (Nat.zero_le _) (by omega)
        have hlen1 : (matBits m n A).length = m * n := matBitsFrom_length n A 0 m
        have hlen2 : (matBits m n A').length = m * n := matBitsFrom_length n A' 0 m
        have hvalLt : bitsToNat (matBits m n A) < bitsToNat (matBits m n A') :=
          bitsToNat_lt_of_lexLt _ _ (hlen1.trans hlen2.symm) hlexLt
        have hvalBd : bitsToNat (matBits m n A') < 2 ^ (m * n) := by
          have := bitsToNat_lt (matBits m n A'); rwa [hlen2] at this
        have hpotLt : pot A' < d := by subst hpot; dsimp only [pot]; omega
        obtain ⟨M', hMfree, hMedge, hMdl⟩ :=
          ih (pot A') hpotLt A' rfl (fun hb => hAfree (hasBicliqueM_of_swapCol hj hb))
        exact ⟨M', hMfree, hMedge.trans (edgeCountM_swapCol hj A), hMdl⟩
    · -- Row violation: perform `swapRow i A`
      have hviol : ∃ i, i + 1 < m ∧ ∃ c < n,
          (∀ k < c, A i k = A (i + 1) k) ∧ A (i + 1) c = true ∧ A i c = false := by
        apply Classical.byContradiction
        intro hno
        apply hrow
        intro i hi c hc hprev
        cases h1 : A (i + 1) c
        · exact Or.inl rfl
        · cases h0 : A i c
          · exact absurd ⟨i, hi, c, hc, hprev, h1, h0⟩ hno
          · exact Or.inr rfl
      obtain ⟨i, hi, c, hc, hprev, h1, h0⟩ := hviol
      let A' := swapRow i A
      have hlexLt : LexLt (matBits m n A) (matBits m n A') :=
        matBitsFrom_lexLt_swapRow A hi hc hprev h0 h1 0 m (Nat.zero_le _) (by omega)
      have hlen1 : (matBits m n A).length = m * n := matBitsFrom_length n A 0 m
      have hlen2 : (matBits m n A').length = m * n := matBitsFrom_length n A' 0 m
      have hvalLt : bitsToNat (matBits m n A) < bitsToNat (matBits m n A') :=
        bitsToNat_lt_of_lexLt _ _ (hlen1.trans hlen2.symm) hlexLt
      have hvalBd : bitsToNat (matBits m n A') < 2 ^ (m * n) := by
        have := bitsToNat_lt (matBits m n A'); rwa [hlen2] at this
      have hpotLt : pot A' < d := by subst hpot; dsimp only [pot]; omega
      obtain ⟨M', hMfree, hMedge, hMdl⟩ :=
        ih (pot A') hpotLt A' rfl (fun hb => hAfree (hasBicliqueM_of_swapRow hi hb))
      exact ⟨M', hMfree, hMedge.trans (edgeCountM_swapRow hi A), hMdl⟩

#print axioms exists_doubleLex_preserving

end ZarankiewiczDoubleLex
