import ZarankiewiczStep1.ZarankiewiczWitness

/-!
  # Verified Roman (1975) Upper Bound for Zarankiewicz Numbers

  Dependency-free Lean 4 proof (standard axioms `[propext, Classical.choice, Quot.sound]`
  only, NO `native_decide`) of Roman's (1975) double-counting + convexity upper bound:

  For any `m × n` `K_{s,t}`-free Boolean matrix `M` with `s ≥ 1`, `t ≥ 1`, and any
  integer tangent parameter `k ≥ t - 1`:

    `choose k (t - 1) * edgeCountM m n M ≤ (s - 1) * choose n t + m * (t - 1) * choose (k + 1) t`

  hence `UpperBoundM m n s t (((s - 1) * choose n t + m * (t - 1) * choose (k + 1) t) / choose k (t - 1))`.
-/

namespace ZarankiewiczRoman

open ZarankiewiczDoubleLex ZarankiewiczWitness

/-! ## Binomial Coefficients & Convexity Tangent Inequality -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_mono_left : ∀ {a b : Nat} (k : Nat), a ≤ b → choose a k ≤ choose b k := by
  intro a b k hab
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    cases k with
    | zero => simp [choose]
    | succ k' =>
      simp only [choose]
      omega

theorem choose_pos_of_le : ∀ {k n : Nat}, k ≤ n → 0 < choose n k := by
  intro k n
  induction n generalizing k with
  | zero =>
    intro h
    have : k = 0 := by omega
    subst this; simp [choose]
  | succ n ih =>
    intro h
    cases k with
    | zero => simp [choose]
    | succ k' =>
      simp only [choose]
      have := ih (k := k') (by omega)
      omega

theorem mul_choose_succ : ∀ (n k : Nat),
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => simp [choose]
    | succ k' => simp [choose]
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      simp only [choose]
      have h1 := ih 0
      simp only [choose] at h1
      omega
    | succ k' =>
      have h1 := ih k'
      have h2 := ih (k' + 1)
      have hpas_l : choose (n + 2) (k' + 2) = choose (n + 1) (k' + 1) + choose (n + 1) (k' + 2) := rfl
      rw [hpas_l, Nat.mul_add, h2]
      have h3 : (k' + 1 + 1) * choose (n + 1) (k' + 1) =
          (k' + 1) * choose (n + 1) (k' + 1) + choose (n + 1) (k' + 1) :=
        Nat.succ_mul (k' + 1) _
      rw [h3, h1]
      have hpas_r : choose (n + 1) (k' + 1) = choose n k' + choose n (k' + 1) := rfl
      rw [hpas_r]
      have h4 : (n + 1 + 1) * (choose n k' + choose n (k' + 1)) =
          (n + 1) * choose n k' + choose n k' + ((n + 1) * choose n (k' + 1) + choose n (k' + 1)) := by
        rw [Nat.mul_add, Nat.succ_mul (n + 1), Nat.succ_mul (n + 1)]
      omega

/-- Exact tangent equality at `d = k`:
    `choose k (t - 1) * k = choose k t + (t - 1) * choose (k + 1) t`. -/
theorem roman_tangent_eq (k t : Nat) (ht : t ≥ 1) :
    choose k (t - 1) * k = choose k t + (t - 1) * choose (k + 1) t := by
  cases t with
  | zero => omega
  | succ t' =>
    simp only [Nat.add_sub_cancel]
    have hmul := mul_choose_succ k t'
    have hpas : choose (k + 1) (t' + 1) = choose k t' + choose k (t' + 1) := rfl
    have h1 : (t' + 1) * choose (k + 1) (t' + 1) =
        t' * choose (k + 1) (t' + 1) + choose (k + 1) (t' + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    have h2 : (k + 1) * choose k t' = choose k t' * k + choose k t' := by
      rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one]
    omega

/-- **Roman Convexity Inequality**: for all `t ≥ 1` and all `k, d : Nat`,
    `choose k (t - 1) * d ≤ choose d t + (t - 1) * choose (k + 1) t`. -/
theorem roman_convexity (k t d : Nat) (ht : t ≥ 1) :
    choose k (t - 1) * d ≤ choose d t + (t - 1) * choose (k + 1) t := by
  cases t with
  | zero => omega
  | succ t' =>
    simp only [Nat.add_sub_cancel]
    have heq := roman_tangent_eq k (t' + 1) (by omega)
    simp only [Nat.add_sub_cancel] at heq
    by_cases hdk : d ≤ k
    · -- Downward induction from `d = k`
      obtain ⟨delta, hdelta⟩ : ∃ delta, d + delta = k := ⟨k - d, by omega⟩
      induction delta generalizing d with
      | zero =>
        have : d = k := by omega
        subst this; omega
      | succ delta ih =>
        have hstep := ih (d + 1) (by omega) (by omega)
        have hmono : choose d t' ≤ choose k t' := choose_mono_left t' (by omega)
        have hpas : choose (d + 1) (t' + 1) = choose d t' + choose d (t' + 1) := rfl
        have hmul : choose k t' * (d + 1) = choose k t' * d + choose k t' := by
          rw [Nat.mul_add, Nat.mul_one]
        omega
    · -- Upward induction from `d = k`
      obtain ⟨delta, hdelta⟩ : ∃ delta, k + delta = d := ⟨d - k, by omega⟩
      clear hdk
      induction delta generalizing d with
      | zero =>
        have : d = k := by omega
        subst this; omega
      | succ delta ih =>
        have hstep := ih (d - 1) (by omega)
        have hd1 : d - 1 + 1 = d := by omega
        have hmono : choose k t' ≤ choose (d - 1) t' := choose_mono_left t' (by omega)
        have hpas : choose d (t' + 1) = choose (d - 1) t' + choose (d - 1) (t' + 1) := by
          rw [← hd1]; rfl
        have hmul : choose k t' * d = choose k t' * (d - 1) + choose k t' := by
          conv => lhs; rw [← hd1]
          rw [Nat.mul_add, Nat.mul_one]
        omega

/-! ## Subsets and Double-Counting of `K_{1,t}` Stars -/

/-- All `t`-element subsets of `{0, …, n - 1}`, as strictly decreasing `Nodup` lists. -/
def subsetsR : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, t + 1 => (subsetsR n t).map (n :: ·) ++ subsetsR n (t + 1)

theorem subsetsR_length (n t : Nat) : (subsetsR n t).length = choose n t := by
  induction n generalizing t with
  | zero =>
    cases t <;> simp [subsetsR, choose]
  | succ n ih =>
    cases t with
    | zero => simp [subsetsR, choose]
    | succ t' =>
      simp only [subsetsR, choose, List.length_append, List.length_map, ih]

theorem subsetsR_valid (n : Nat) : ∀ (t : Nat) (cs : List Nat),
    cs ∈ subsetsR n t → cs.length = t ∧ (∀ c ∈ cs, c < n) ∧ cs.Nodup := by
  induction n with
  | zero =>
    intro t cs hcs
    cases t with
    | zero =>
      simp only [subsetsR, List.mem_cons, List.not_mem_nil, or_false] at hcs
      subst hcs
      exact ⟨rfl, nofun, .nil⟩
    | succ _ => simp [subsetsR] at hcs
  | succ n ih =>
    intro t cs hcs
    cases t with
    | zero =>
      simp only [subsetsR, List.mem_cons, List.not_mem_nil, or_false] at hcs
      subst hcs
      exact ⟨rfl, nofun, .nil⟩
    | succ t' =>
      simp only [subsetsR, List.mem_append, List.mem_map] at hcs
      rcases hcs with ⟨tl, htl, rfl⟩ | hcs
      · obtain ⟨hlen, hbound, hnd⟩ := ih t' tl htl
        refine ⟨by simp [hlen], ?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hctl
          · omega
          · exact Nat.lt_succ_of_lt (hbound c hctl)
        · rw [List.nodup_cons]
          exact ⟨fun hmem => Nat.lt_irrefl n (hbound n hmem), hnd⟩
      · obtain ⟨hlen, hbound, hnd⟩ := ih (t' + 1) cs hcs
        exact ⟨hlen, fun c hc => Nat.lt_succ_of_lt (hbound c hc), hnd⟩

/-- Indicator: `true` iff row `r` has `1` in every column of `cs`. -/
def rowCovers (M : Nat → Nat → Bool) (r : Nat) (cs : List Nat) : Bool :=
  cs.all (M r)

/-- Number of `t`-subsets of `{0, …, n - 1}` covered by row `r` equals `choose (rowWeight n M r) t`. -/
theorem count_rowCovers_eq_choose (M : Nat → Nat → Bool) (r : Nat) :
    ∀ n t, ((subsetsR n t).filter (rowCovers M r)).length = choose (rowWeight n M r) t := by
  intro n
  induction n with
  | zero =>
    intro t
    cases t <;> simp [subsetsR, List.filter_cons, rowCovers, rowWeight, choose]
  | succ n ih =>
    intro t
    cases t with
    | zero =>
      simp [subsetsR, List.filter_cons, rowCovers, choose]
    | succ t' =>
      rw [subsetsR, List.filter_append, List.length_append, ih (t' + 1)]
      have hwt : rowWeight (n + 1) M r = rowWeight n M r + if M r n then 1 else 0 := by
        rw [rowWeight, List.range_succ, List.filter_append, List.length_append, rowWeight]
        simp only [List.filter_cons, List.filter_nil]
        split <;> simp [*]
      rw [hwt]
      cases hmrn : M r n with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hzero : (((subsetsR n t').map (n :: ·)).filter (rowCovers M r)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro cs hcs
          obtain ⟨tl, _, rfl⟩ := List.mem_map.mp hcs
          simp [rowCovers, hmrn]
        rw [hzero, Nat.zero_add]
      | true =>
        simp only [↓reduceIte]
        have hmap_filter : (((subsetsR n t').map (n :: ·)).filter (rowCovers M r)).length =
            ((subsetsR n t').filter (rowCovers M r)).length := by
          have hcomp : ∀ l : List (List Nat),
              ((l.map (n :: ·)).filter (rowCovers M r)).length = (l.filter (rowCovers M r)).length := by
            intro l
            induction l with
            | nil => simp
            | cons a tl ihl =>
              simp only [List.map_cons, List.filter_cons, rowCovers, List.all_cons, hmrn, Bool.true_and]
              by_cases ha : a.all (M r) = true
              · simp only [ha, ↓reduceIte, List.length_cons, ihl]
              · simp only [ha, Bool.false_eq_true, ↓reduceIte, ihl]
          exact hcomp (subsetsR n t')
        rw [hmap_filter, ih t']
        rfl

/-- If `M` is `K_{s,t}`-free and `cs ∈ subsetsR n t`, then at most `s - 1` rows cover `cs`. -/
theorem count_rows_covering_le (m n s t : Nat) (M : Nat → Nat → Bool)
    (hfree : ¬ HasBicliqueM m n s t M) (cs : List Nat) (hcs : cs ∈ subsetsR n t) :
    ((List.range m).filter (fun r => rowCovers M r cs)).length ≤ s - 1 := by
  by_cases hs : s = 0
  · subst hs
    exfalso
    obtain ⟨clen, cbound, cnd⟩ := subsetsR_valid n t cs hcs
    exact hfree ⟨[], cs, rfl, nofun, .nil, clen, cbound, cnd, nofun⟩
  · apply Classical.byContradiction
    intro hgt
    have hge : s ≤ ((List.range m).filter (fun r => rowCovers M r cs)).length := by omega
    let rs := ((List.range m).filter (fun r => rowCovers M r cs)).take s
    have hrlen : rs.length = s := by
      simp only [rs, List.length_take]
      omega
    have hsub : ∀ r ∈ rs, r ∈ (List.range m).filter (fun r => rowCovers M r cs) :=
      fun r hr => List.mem_of_mem_take hr
    have hrb : ∀ r ∈ rs, r < m := by
      intro r hr
      have := (List.mem_filter.mp (hsub r hr)).1
      exact List.mem_range.mp this
    have hrnd : rs.Nodup := by
      have hnd_range : (List.range m).Nodup := List.nodup_range
      exact (hnd_range.filter _).take
    obtain ⟨clen, cbound, cnd⟩ := subsetsR_valid n t cs hcs
    have hall : ∀ r ∈ rs, ∀ c ∈ cs, M r c = true := by
      intro r hr c hc
      have hcov := (List.mem_filter.mp (hsub r hr)).2
      exact List.all_eq_true.mp hcov c hc
    exact hfree ⟨rs, cs, hrlen, hrb, hrnd, clen, cbound, cnd, hall⟩

/-! ## Double-Summation Swap -/

private theorem sumNat_append' (l1 l2 : List Nat) :
    sumNat (l1 ++ l2) = sumNat l1 + sumNat l2 := by
  induction l1 with
  | nil => simp [sumNat]
  | cons a t ih => simp [sumNat, ih]; omega

private theorem sumNat_add' (l : List α) (f g : α → Nat) :
    sumNat (l.map fun x => f x + g x) = sumNat (l.map f) + sumNat (l.map g) := by
  induction l with
  | nil => simp [sumNat]
  | cons a t ih => simp [sumNat, ih]; omega

private theorem sumNat_const' (l : List α) (c : Nat) :
    sumNat (l.map fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumNat]
  | cons _ t ih => simp only [List.map_cons, sumNat, List.length_cons, ih, Nat.succ_mul]; omega

private theorem sumNat_mul_left (l : List α) (c : Nat) (f : α → Nat) :
    sumNat (l.map fun x => c * f x) = c * sumNat (l.map f) := by
  induction l with
  | nil => simp [sumNat]
  | cons a t ih => simp only [List.map_cons, sumNat, ih, Nat.mul_add]

private theorem sumNat_le' (l : List α) (f g : α → Nat) (hle : ∀ x ∈ l, f x ≤ g x) :
    sumNat (l.map f) ≤ sumNat (l.map g) := by
  induction l with
  | nil => simp [sumNat]
  | cons a t ih =>
    simp only [List.map_cons, sumNat]
    have h1 := hle a (.head _)
    have h2 := ih (fun x hx => hle x (.tail _ hx))
    omega

private theorem sumNat_filter_swap {α β : Type} (la : List α) (lb : List β) (P : α → β → Bool) :
    sumNat (la.map fun a => (lb.filter (P a)).length) =
    sumNat (lb.map fun b => (la.filter (fun a => P a b)).length) := by
  induction la with
  | nil =>
    simp only [List.map_nil, sumNat]
    have : lb.map (fun b => (([] : List α).filter (fun a => P a b)).length) = lb.map (fun _ => 0) := by
      apply List.map_congr_left; intro _ _; simp
    rw [this, sumNat_const', Nat.mul_zero]
  | cons a ta ih =>
    simp only [List.map_cons, sumNat, ih]
    have hstep : ∀ b, ((a :: ta).filter (fun x => P x b)).length =
        (if P a b then 1 else 0) + (ta.filter (fun x => P x b)).length := by
      intro b
      simp only [List.filter_cons]
      cases P a b <;> simp <;> omega
    have hcongr : lb.map (fun b => ((a :: ta).filter (fun x => P x b)).length) =
        lb.map (fun b => (if P a b then 1 else 0) + (ta.filter (fun x => P x b)).length) := by
      apply List.map_congr_left; intro b _; exact hstep b
    rw [hcongr, sumNat_add']
    congr 1
    clear ih hstep hcongr
    induction lb with
    | nil => simp [sumNat]
    | cons b tb ihb =>
      simp only [List.filter_cons, List.map_cons, sumNat]
      cases P a b <;> simp [ihb] <;> omega

/-! ## Main Theorem: Roman (1975) Upper Bound -/

/-- **Roman (1975) Upper Bound (Multiplicative Form)**:
    For any `K_{s,t}`-free `m × n` matrix `M` (`t ≥ 1`) and any `k : Nat`,
    `choose k (t - 1) * edgeCountM m n M ≤ (s - 1) * choose n t + m * (t - 1) * choose (k + 1) t`. -/
theorem roman_mul_bound (m n s t k : Nat) (ht : t ≥ 1) (M : Nat → Nat → Bool)
    (hfree : ¬ HasBicliqueM m n s t M) :
    choose k (t - 1) * edgeCountM m n M ≤
      (s - 1) * choose n t + m * ((t - 1) * choose (k + 1) t) := by
  -- Step 1: Double-count K_{1,t} stars
  have hstars : sumNat ((List.range m).map fun r => choose (rowWeight n M r) t) ≤
      (s - 1) * choose n t := by
    have h1 : (List.range m).map (fun r => choose (rowWeight n M r) t) =
        (List.range m).map (fun r => ((subsetsR n t).filter (rowCovers M r)).length) := by
      apply List.map_congr_left
      intro r _
      exact (count_rowCovers_eq_choose M r n t).symm
    rw [h1, sumNat_filter_swap]
    calc sumNat ((subsetsR n t).map fun cs => ((List.range m).filter (fun r => rowCovers M r cs)).length)
        ≤ sumNat ((subsetsR n t).map fun _ => s - 1) :=
          sumNat_le' _ _ _ (fun cs hcs => count_rows_covering_le m n s t M hfree cs hcs)
      _ = (subsetsR n t).length * (s - 1) := sumNat_const' _ _
      _ = (s - 1) * choose n t := by rw [subsetsR_length, Nat.mul_comm]
  -- Step 2: Apply convexity tangent inequality to every row
  have hconv : sumNat ((List.range m).map fun r => choose k (t - 1) * rowWeight n M r) ≤
      sumNat ((List.range m).map fun r => choose (rowWeight n M r) t + (t - 1) * choose (k + 1) t) :=
    sumNat_le' _ _ _ (fun r _ => roman_convexity k t (rowWeight n M r) ht)
  rw [sumNat_mul_left, sumNat_add', sumNat_const', List.length_range] at hconv
  unfold edgeCountM
  omega

/-- **Roman (1975) Upper Bound**:
    For any `t ≥ 1` and `k ≥ t - 1`,
    `Z(m, n, s, t) ≤ ((s - 1) * choose n t + m * (t - 1) * choose (k + 1) t) / choose k (t - 1)`. -/
theorem upperBound_roman (m n s t k : Nat) (ht : t ≥ 1) (hk : t - 1 ≤ k) :
    UpperBoundM m n s t
      (((s - 1) * choose n t + m * ((t - 1) * choose (k + 1) t)) / choose k (t - 1)) := by
  intro M hfree
  have hpos : 0 < choose k (t - 1) := choose_pos_of_le hk
  have hmul := roman_mul_bound m n s t k ht M hfree
  exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.mul_comm]; exact hmul)

/-! ## Formally Verified Roman Upper Bounds on the `K_{3,3}` and `K_{4,4}` Frontiers -/

/-- `Z(25, 25, 3, 3) ≤ 283` (Roman bound with `k = 11`). -/
theorem Z_25_25_3_3_upper_roman : UpperBoundM 25 25 3 3 283 :=
  upperBound_roman 25 25 3 3 11 (by omega) (by omega)

/-- `Z(26, 26, 3, 3) ≤ 302` (Roman bound with `k = 11`). -/
theorem Z_26_26_3_3_upper_roman : UpperBoundM 26 26 3 3 302 :=
  upperBound_roman 26 26 3 3 11 (by omega) (by omega)

/-- `Z(14, 14, 4, 4) ≤ 140` (Roman bound with `k = 9`). -/
theorem Z_14_14_4_4_upper_roman : UpperBoundM 14 14 4 4 140 :=
  upperBound_roman 14 14 4 4 9 (by omega) (by omega)

/-- `Z(15, 15, 4, 4) ≤ 157` (Roman bound with `k = 10`). -/
theorem Z_15_15_4_4_upper_roman : UpperBoundM 15 15 4 4 157 :=
  upperBound_roman 15 15 4 4 10 (by omega) (by omega)

/-- `Z(16, 16, 4, 4) ≤ 177` (Roman bound with `k = 10`). -/
theorem Z_16_16_4_4_upper_roman : UpperBoundM 16 16 4 4 177 :=
  upperBound_roman 16 16 4 4 10 (by omega) (by omega)

#print axioms upperBound_roman
#print axioms Z_25_25_3_3_upper_roman
#print axioms Z_14_14_4_4_upper_roman

end ZarankiewiczRoman
