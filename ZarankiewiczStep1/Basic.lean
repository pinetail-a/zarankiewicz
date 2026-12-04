import LRATCatcher.Reflect

/-!
  # Verified Zarankiewicz Encoding (`ZarankiewiczStep1.Basic`)

  End-to-end verified bounds for Zarankiewicz numbers `Z(m, n, s, t)`:
  the maximum number of `true` entries (edges) in an `m × n` Boolean matrix
  (bipartite graph with parts of size `m` and `n`) that contains no `s × t`
  all-`true` submatrix (`K_{s,t}`).

  * **Lower bound** `Z(m, n, s, t) ≥ k`: an explicit matrix `f` checked by
    `native_decide` via `checkZarankiewiczWitness`.
  * **Upper bound** `Z(m, n, s, t) ≤ k`: Lean encodes "`K_{s,t}`-free and
    `edgeCount ≥ k + 1`" as a pure CNF (`encodeZarankiewiczUpper m n s t k`)
    without auxiliary variables, an external SAT solver (CaDiCaL) produces an
    LRAT refutation, and `lrat-catcher` imports it as a Lean theorem.
-/

open Std.Sat

namespace ZarankiewiczStep1

/-! ## Variables, subsets, and mathematical predicates -/

/-- Variable index for cell `(i, j)` in an `m × n` matrix (`0 ≤ i < m`, `0 ≤ j < n`). -/
def cellVar (n i j : Nat) : Nat := i * n + j

/-- All `s`-element subsets of `{0, …, n - 1}`, as strictly decreasing `Nodup` lists. -/
def subsets : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, s + 1 =>
    if n < s then [] else (subsets n s).map (n :: ·) ++ subsets n (s + 1)

theorem subsets_valid (n : Nat) : ∀ (s : Nat) (vs : List Nat),
    vs ∈ subsets n s →
    vs.length = s ∧ (∀ v ∈ vs, v < n) ∧ vs.Nodup := by
  induction n with
  | zero =>
    intro s vs hvs
    match s with
    | 0 =>
      simp only [subsets, List.mem_cons, List.not_mem_nil, or_false] at hvs
      subst hvs
      exact ⟨rfl, nofun, .nil⟩
    | _ + 1 => simp [subsets] at hvs
  | succ n ih =>
    intro s vs hvs
    match s with
    | 0 =>
      simp only [subsets, List.mem_cons, List.not_mem_nil, or_false] at hvs
      subst hvs
      exact ⟨rfl, nofun, .nil⟩
    | s + 1 =>
      simp only [subsets] at hvs
      split at hvs
      · exact absurd hvs List.not_mem_nil
      simp only [List.mem_append, List.mem_map] at hvs
      rcases hvs with ⟨tl, htl, rfl⟩ | hvs
      · obtain ⟨hlen, hbound, hnodup⟩ := ih s tl htl
        refine ⟨by simp [hlen], ?_, ?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hvtl
          · omega
          · exact Nat.lt_succ_of_lt (hbound v hvtl)
        · rw [List.nodup_cons]
          exact ⟨fun hmem => Nat.lt_irrefl n (hbound n hmem), hnodup⟩
      · obtain ⟨hlen, hbound, hnodup⟩ := ih (s + 1) vs hvs
        exact ⟨hlen, fun v hv => Nat.lt_succ_of_lt (hbound v hv), hnodup⟩

theorem subsets_complete (n : Nat) : ∀ (s : Nat) (vs : List Nat),
    vs.Nodup → (∀ v ∈ vs, v < n) → vs.length = s →
    ∃ ws ∈ subsets n s, ∀ x, x ∈ ws ↔ x ∈ vs := by
  induction n with
  | zero =>
    intro s vs _ hb hlen
    match vs with
    | [] => subst hlen; exact ⟨[], by simp [subsets], by simp⟩
    | v :: _ => exact absurd (hb v (.head _)) (Nat.not_lt_zero v)
  | succ n ih =>
    intro s vs hnd hb hlen
    match s with
    | 0 =>
      have hnil := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      exact ⟨[], by simp [subsets], by simp⟩
    | s + 1 =>
      have hsn : ¬ n < s := by
        have := hnd.length_le_of_subset (l₂ := List.range (n + 1))
          (fun v hv => List.mem_range.mpr (hb v hv))
        rw [hlen, List.length_range] at this
        omega
      rcases Classical.em (n ∈ vs) with hn | hn
      · have hb' : ∀ v ∈ vs.erase n, v < n := by
          intro v hv
          have hne : v ≠ n := (hnd.mem_erase_iff.mp hv).1
          have := hb v (List.mem_of_mem_erase hv)
          omega
        have hlen' : (vs.erase n).length = s := by
          rw [List.length_erase_of_mem hn, hlen]; omega
        obtain ⟨ws, hws, hiff⟩ := ih s (vs.erase n) (hnd.erase n) hb' hlen'
        refine ⟨n :: ws, ?_, ?_⟩
        · simp only [subsets, hsn, ite_false, List.mem_append, List.mem_map]
          exact Or.inl ⟨ws, hws, rfl⟩
        · intro x
          simp only [List.mem_cons, hiff x, hnd.mem_erase_iff]
          constructor
          · intro hx
            rcases hx with rfl | ⟨_, hx⟩
            · exact hn
            · exact hx
          · intro hx
            rcases Classical.em (x = n) with rfl | hne
            · exact Or.inl rfl
            · exact Or.inr ⟨hne, hx⟩
      · have hb' : ∀ v ∈ vs, v < n := by
          intro v hv
          rcases Classical.em (v = n) with rfl | hne
          · exact absurd hv hn
          · have := hb v hv; omega
        obtain ⟨ws, hws, hiff⟩ := ih (s + 1) vs hnd hb' hlen
        refine ⟨ws, ?_, hiff⟩
        simp only [subsets, hsn, ite_false, List.mem_append]
        exact Or.inr hws

/-- `f` contains an `s × t` all-`true` biclique `K_{s,t}`. -/
def hasBiclique (m n s t : Nat) (f : Nat → Bool) : Prop :=
  ∃ (rs cs : List Nat),
    rs.length = s ∧ (∀ r ∈ rs, r < m) ∧ rs.Nodup ∧
    cs.length = t ∧ (∀ c ∈ cs, c < n) ∧ cs.Nodup ∧
    (∀ r ∈ rs, ∀ c ∈ cs, f (cellVar n r c) = true)

/-- Number of `true` cells in the `m × n` matrix `f`. -/
def edgeCount (m n : Nat) (f : Nat → Bool) : Nat :=
  ((List.range (m * n)).filter f).length

/-- Witness predicate for `Z(m, n, s, t) ≥ k`. -/
def IsZarankiewiczWitness (m n s t k : Nat) (f : Nat → Bool) : Prop :=
  ¬ hasBiclique m n s t f ∧ edgeCount m n f ≥ k

/-- Upper bound predicate `Z(m, n, s, t) ≤ k`. -/
def zarankiewiczUpper (m n s t k : Nat) : Prop :=
  ∀ f : Nat → Bool, ¬ hasBiclique m n s t f → edgeCount m n f ≤ k

/-- Exact Zarankiewicz number `Z(m, n, s, t) = k`. -/
def zarankiewiczNumber (m n s t k : Nat) : Prop :=
  (∃ f : Nat → Bool, IsZarankiewiczWitness m n s t k f) ∧ zarankiewiczUpper m n s t k

/-! ## Pure CNF encoding for the upper bound `Z(m, n, s, t) ≤ k` -/

/-- Variables of the `rs × cs` submatrix. -/
def bicliqueVars (n : Nat) (rs cs : List Nat) : List Nat :=
  rs.flatMap fun r => cs.map fun c => cellVar n r c

/-- Clause forbidding the `rs × cs` submatrix from being all `true`. -/
def forbidBicliqueClause (n : Nat) (rs cs : List Nat) : CNF.Clause Nat :=
  CNF.Clause.ofLiterals ((bicliqueVars n rs cs).map fun v => (v, false))

/-- All `K_{s,t}`-forbidding clauses. -/
def forbidBicliqueClauses (m n s t : Nat) : List (CNF.Clause Nat) :=
  (subsets m s).flatMap fun rs =>
    (subsets n t).map fun cs =>
      forbidBicliqueClause n rs cs

/-- Clause forcing at least one cell in `vs` to be `true`. -/
def atLeastOneTrueClause (vs : List Nat) : CNF.Clause Nat :=
  CNF.Clause.ofLiterals (vs.map fun v => (v, true))

/-- Clauses forcing `edgeCount ≥ k + 1` (equivalently, at most `m*n - (k+1)` false cells).
    Every subset of size `m*n - k` must contain at least one `true` cell. -/
def minEdgeClauses (m n k : Nat) : List (CNF.Clause Nat) :=
  (subsets (m * n) (m * n - k)).map atLeastOneTrueClause

/-- CNF encoding of "`f` is `K_{s,t}`-free and has at least `k + 1` edges".
    When `k < m * n`, unsatisfiability of this CNF implies `Z(m, n, s, t) ≤ k`. -/
def encodeZarankiewiczUpper (m n s t k : Nat) : CNF Nat :=
  { clauses := (forbidBicliqueClauses m n s t ++ minEdgeClauses m n k).toArray }

/-! ## Encoding soundness -/

theorem bicliqueVars_complete (n : Nat) (rs cs : List Nat)
    (r c : Nat) (hr : r ∈ rs) (hc : c ∈ cs) :
    cellVar n r c ∈ bicliqueVars n rs cs := by
  simp only [bicliqueVars, List.mem_flatMap, List.mem_map]
  exact ⟨r, hr, c, hc, rfl⟩

theorem bicliqueVars_mem (n : Nat) (rs cs : List Nat) (v : Nat)
    (hv : v ∈ bicliqueVars n rs cs) :
    ∃ r c, r ∈ rs ∧ c ∈ cs ∧ v = cellVar n r c := by
  simp only [bicliqueVars, List.mem_flatMap, List.mem_map] at hv
  obtain ⟨r, hr, c, hc, rfl⟩ := hv
  exact ⟨r, c, hr, hc, rfl⟩

theorem no_biclique_satisfies_clause (m n s t : Nat) (f : Nat → Bool)
    (hfree : ¬ hasBiclique m n s t f) (rs cs : List Nat)
    (hrs : rs ∈ subsets m s) (hcs : cs ∈ subsets n t) :
    CNF.Clause.eval f (forbidBicliqueClause n rs cs) = true := by
  obtain ⟨rlen, rbound, rnodup⟩ := subsets_valid m s rs hrs
  obtain ⟨clen, cbound, cnodup⟩ := subsets_valid n t cs hcs
  have hnotall : ¬ (∀ r ∈ rs, ∀ c ∈ cs, f (cellVar n r c) = true) := by
    intro hall
    exact hfree ⟨rs, cs, rlen, rbound, rnodup, clen, cbound, cnodup, hall⟩
  have hex : ∃ r c, r ∈ rs ∧ c ∈ cs ∧ f (cellVar n r c) = false := by
    apply Classical.byContradiction
    intro hno
    apply hnotall
    intro r hr c hc
    cases hv : f (cellVar n r c)
    · exact absurd ⟨r, c, hr, hc, hv⟩ hno
    · rfl
  obtain ⟨r, c, hr, hc, hf⟩ := hex
  simp only [forbidBicliqueClause, LRATCatcher.eval_ofLiterals, List.any_map, List.any_eq_true]
  exact ⟨cellVar n r c, bicliqueVars_complete n rs cs r c hr hc, by simp [Function.comp, hf]⟩

theorem filter_true_add_false (l : List Nat) (f : Nat → Bool) :
    (l.filter f).length + (l.filter (fun x => !f x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases h : f a <;> simp [h] <;> omega

theorem edgeCount_satisfies_clause (m n k : Nat) (f : Nat → Bool)
    (hk : edgeCount m n f ≥ k + 1) (vs : List Nat)
    (hvs : vs ∈ subsets (m * n) (m * n - k)) :
    CNF.Clause.eval f (atLeastOneTrueClause vs) = true := by
  obtain ⟨vlen, vbound, vnodup⟩ := subsets_valid (m * n) (m * n - k) vs hvs
  have hle_mn : edgeCount m n f ≤ m * n := by
    unfold edgeCount
    calc ((List.range (m * n)).filter f).length
        ≤ (List.range (m * n)).length := List.length_filter_le _ _
      _ = m * n := List.length_range
  have hfalse_le : ((List.range (m * n)).filter (fun x => !f x)).length ≤ m * n - (k + 1) := by
    have hsum := filter_true_add_false (List.range (m * n)) f
    rw [List.length_range] at hsum
    change edgeCount m n f + ((List.range (m * n)).filter (fun x => !f x)).length = m * n at hsum
    omega
  have hex : ∃ v ∈ vs, f v = true := by
    apply Classical.byContradiction
    intro hno
    have hsub : vs ⊆ (List.range (m * n)).filter (fun x => !f x) := by
      intro v hv
      rw [List.mem_filter]
      refine ⟨List.mem_range.mpr (vbound v hv), ?_⟩
      cases hfv : f v
      · rfl
      · exact absurd ⟨v, hv, hfv⟩ hno
    have hlen_le := vnodup.length_le_of_subset hsub
    rw [vlen] at hlen_le
    omega
  obtain ⟨v, hv, hfv⟩ := hex
  simp only [atLeastOneTrueClause, LRATCatcher.eval_ofLiterals, List.any_map, List.any_eq_true]
  exact ⟨v, hv, by simp [Function.comp, hfv]⟩

theorem clause_sat_of_mem (m n s t k : Nat) (f : Nat → Bool)
    (hfree : ¬ hasBiclique m n s t f) (hk : edgeCount m n f ≥ k + 1)
    (cl : CNF.Clause Nat) (hcl : cl ∈ (encodeZarankiewiczUpper m n s t k).clauses) :
    CNF.Clause.eval f cl = true := by
  simp only [encodeZarankiewiczUpper, List.mem_toArray, List.mem_append] at hcl
  rcases hcl with hcl | hcl
  · simp only [forbidBicliqueClauses, List.mem_flatMap, List.mem_map] at hcl
    obtain ⟨rs, hrs, cs, hcs, rfl⟩ := hcl
    exact no_biclique_satisfies_clause m n s t f hfree rs cs hrs hcs
  · simp only [minEdgeClauses, List.mem_map] at hcl
    obtain ⟨vs, hvs, rfl⟩ := hcl
    exact edgeCount_satisfies_clause m n k f hk vs hvs

/-- **Encoding soundness**: if `encodeZarankiewiczUpper m n s t k` is UNSAT,
    then `Z(m, n, s, t) ≤ k`. -/
theorem upper_of_unsat (m n s t k : Nat)
    (hunsat : (encodeZarankiewiczUpper m n s t k).Unsat) :
    zarankiewiczUpper m n s t k := by
  intro f hfree
  apply Classical.byContradiction
  intro hgt
  have hk : edgeCount m n f ≥ k + 1 := Nat.lt_of_not_le hgt
  have heval := hunsat f
  rw [CNF.eval, Array.all_eq_false'] at heval
  obtain ⟨cl, hcl, hfalse⟩ := heval
  exact hfalse (clause_sat_of_mem m n s t k f hfree hk cl hcl)

/-! ## Witness checking (lower bounds) -/

/-- Boolean check for `IsZarankiewiczWitness m n s t k f`. -/
def checkZarankiewiczWitness (m n s t k : Nat) (f : Nat → Bool) : Bool :=
  ((subsets m s).all fun rs =>
    (subsets n t).all fun cs =>
      (bicliqueVars n rs cs).any fun v => !f v) &&
  decide (edgeCount m n f ≥ k)

theorem checkZarankiewiczWitness_spec (m n s t k : Nat) (f : Nat → Bool)
    (hcheck : checkZarankiewiczWitness m n s t k f = true) :
    IsZarankiewiczWitness m n s t k f := by
  rw [checkZarankiewiczWitness, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨hfreechk, hcnt⟩ := hcheck
  rw [List.all_eq_true] at hfreechk
  refine ⟨?_, hcnt⟩
  intro ⟨rs, cs, rlen, rbound, rnodup, clen, cbound, cnodup, hall⟩
  obtain ⟨rs', hrs', hriff⟩ := subsets_complete m s rs rnodup rbound rlen
  obtain ⟨cs', hcs', hdiff⟩ := subsets_complete n t cs cnodup cbound clen
  have hcchk := hfreechk rs' hrs'
  rw [List.all_eq_true] at hcchk
  have hany := hcchk cs' hcs'
  rw [List.any_eq_true] at hany
  obtain ⟨v, hv, hfv⟩ := hany
  obtain ⟨r, c, hr, hc, rfl⟩ := bicliqueVars_mem n rs' cs' v hv
  have htrue := hall r ((hriff r).mp hr) c ((hdiff c).mp hc)
  simp [htrue] at hfv

end ZarankiewiczStep1
