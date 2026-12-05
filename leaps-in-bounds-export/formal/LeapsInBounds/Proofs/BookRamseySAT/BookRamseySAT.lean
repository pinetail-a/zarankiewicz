import LeapsInBounds.Proofs.BookRamseySAT.KernelRUP

/-!
  # Verified Book Ramsey SAT Encoding with Lex-Leader Symmetry Breaking

  Dependency-free portable module (imports only `KernelRUP`, no Mathlib required)
  that proves upper bounds on Book Ramsey numbers `R(B_m, B_n) ≤ N`:
  1. Formalizes symmetric irreflexive graphs `e : Nat → Nat → Bool` and books `HasBookB`.
  2. Proves **Verified Prefix Lex-Leader Symmetry Breaking**: by maximizing a
     binary potential function on the `plen × N` top strip under adjacent vertex
     transpositions `swapAdj i`, any book-avoiding graph can be transformed into
     an isomorphic book-avoiding graph satisfying `IsLexLeader N plen`.
  3. Encodes both the book-avoidance constraints and the zero-auxiliary-variable
     lex-leader clauses into bitmask CNF (`encodeBookRamsey m n N plen`) and proves
     soundness (`bookRamseyUpper_of_unsat`).
-/

namespace BookRamseySAT

open KernelRUP

/-! ## Subsets and Variable Indexing -/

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

/-- Edge variable in `[0, N*N)` for unordered pair `{u, v}` (`0 ≤ u, v < N`). -/
def edgeVar (N u v : Nat) : Nat := (min u v) * N + (max u v)

/-- Boolean valuation induced by a symmetric graph `e` on `N` vertices. -/
def valOfGraph (N : Nat) (e : Nat → Nat → Bool) : Nat → Bool :=
  fun z => e (z / N) (z % N)

theorem valOfGraph_edgeVar {N u v : Nat} {e : Nat → Nat → Bool}
    (hsym : ∀ x y, e x y = e y x) (hu : u < N) (hv : v < N) :
    valOfGraph N e (edgeVar N u v) = e u v := by
  unfold valOfGraph edgeVar
  have hN : 0 < N := by omega
  let a := min u v
  let b := max u v
  have hb : b < N := by simp [b]; omega
  have hrew : a * N + b = b + N * a := by
    rw [Nat.mul_comm, Nat.add_comm]
  have hdiv : (a * N + b) / N = a := by
    rw [hrew, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hb, Nat.zero_add]
  have hmod : (a * N + b) % N = b := by
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  change e ((a * N + b) / N) ((a * N + b) % N) = e u v
  rw [hdiv, hmod]
  by_cases huv : u ≤ v
  · have ha : a = u := Nat.min_eq_left huv
    have hbm : b = v := Nat.max_eq_right huv
    rw [ha, hbm]
  · have hvu : v ≤ u := by omega
    have ha : a = v := Nat.min_eq_right hvu
    have hbm : b = u := Nat.max_eq_left hvu
    rw [ha, hbm, hsym]

/-! ## Portable Graph & Book Definitions -/

def IsSymIrrefl (N : Nat) (e : Nat → Nat → Bool) : Prop :=
  (∀ x y, e x y = e y x) ∧ (∀ x, x < N → e x x = false)

/-- `e` contains a color-`c` book of `m` pages on `{0, …, N-1}`. -/
def HasBookB (N : Nat) (e : Nat → Nat → Bool) (c : Bool) (m : Nat) : Prop :=
  ∃ u v : Nat, u < N ∧ v < N ∧ u ≠ v ∧ e u v = c ∧
    ∃ ws : List Nat, ws.length = m ∧ ws.Nodup ∧
      ∀ w ∈ ws, w < N ∧ w ≠ u ∧ w ≠ v ∧ e u w = c ∧ e v w = c

/-- Portable upper bound statement matching `BookNearDiagonal.BookPortable.Upper`:
    every symmetric irreflexive 2-coloring of `K_N` has a red `B_m` or blue `B_n`. -/
def UpperPortable (m n N : Nat) : Prop :=
  ∀ e : Nat → Nat → Bool, IsSymIrrefl N e → HasBookB N e true m ∨ HasBookB N e false n

/-! ## Verified Adjacent Transposition & Strip Potential -/

def swapV (i x : Nat) : Nat :=
  if x == i then i + 1 else if x == i + 1 then i else x

theorem swapV_invol (i x : Nat) : swapV i (swapV i x) = x := by
  unfold swapV
  by_cases h1 : x = i
  · subst h1; simp
  · by_cases h2 : x = i + 1
    · subst h2; simp
    · have hb1 : (x == i) = false := beq_false_of_ne h1
      have hb2 : (x == i + 1) = false := beq_false_of_ne h2
      simp [hb1, hb2]

theorem swapV_inj (i : Nat) {x y : Nat} (h : swapV i x = swapV i y) : x = y := by
  have := congrArg (swapV i) h
  rwa [swapV_invol, swapV_invol] at this

theorem swapV_lt {N i x : Nat} (hi : i + 1 < N) (hx : x < N) : swapV i x < N := by
  unfold swapV
  split
  · exact hi
  · split <;> omega

theorem swapV_of_lt {i x : Nat} (hx : x < i) : swapV i x = x := by
  unfold swapV
  have h1 : (x == i) = false := beq_false_of_ne (by omega)
  have h2 : (x == i + 1) = false := beq_false_of_ne (by omega)
  simp [h1, h2]

def swapAdj (i : Nat) (e : Nat → Nat → Bool) : Nat → Nat → Bool :=
  fun x y => e (swapV i x) (swapV i y)

theorem swapAdj_symIrrefl {N i : Nat} {e : Nat → Nat → Bool}
    (hi : i + 1 < N) (he : IsSymIrrefl N e) : IsSymIrrefl N (swapAdj i e) := by
  refine ⟨fun x y => he.1 _ _, fun x hx => he.2 _ (swapV_lt hi hx)⟩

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

theorem hasBookB_of_swapAdj {N i : Nat} {e : Nat → Nat → Bool} {c : Bool} {m : Nat}
    (hi : i + 1 < N) (h : HasBookB N (swapAdj i e) c m) : HasBookB N e c m := by
  obtain ⟨u, v, hu, hv, huv, heuv, ws, hlen, hnd, hws⟩ := h
  refine ⟨swapV i u, swapV i v, swapV_lt hi hu, swapV_lt hi hv,
    fun heq => huv (swapV_inj i heq), heuv,
    ws.map (swapV i), by simp [hlen], nodup_map_of_inj (fun _ _ => swapV_inj i) hnd, ?_⟩
  intro w' hw'
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
  obtain ⟨hwN, hwu, hwv, heu, hev⟩ := hws w hw
  exact ⟨swapV_lt hi hwN, fun h1 => hwu (swapV_inj i h1), fun h2 => hwv (swapV_inj i h2), heu, hev⟩

/-! ### Binary Lexicographic Potential on the `plen × N` Top Strip -/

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
  | cons p ps ih =>
    cases p <;> exact ⟨rfl, ih⟩

def rowBits (N a : Nat) (e : Nat → Nat → Bool) : List Bool :=
  (List.range N).map (e a)

def stripFrom (N : Nat) (e : Nat → Nat → Bool) : Nat → Nat → List Bool
  | _, 0 => []
  | a, rem + 1 => rowBits N a e ++ stripFrom N e (a + 1) rem

def stripBits (N plen : Nat) (e : Nat → Nat → Bool) : List Bool :=
  stripFrom N e 0 plen

theorem stripFrom_length (N : Nat) (e : Nat → Nat → Bool) :
    ∀ (a rem : Nat), (stripFrom N e a rem).length = rem * N
  | _, 0 => by simp [stripFrom]
  | a, rem + 1 => by
    simp [stripFrom, rowBits, stripFrom_length N e (a + 1) rem, Nat.succ_mul, Nat.add_comm]

theorem rowBits_eq_of_agree {N i s : Nat} (e : Nat → Nat → Bool)
    (hsi : s < i) (heq : e s i = e s (i + 1)) :
    rowBits N s e = rowBits N s (swapAdj i e) := by
  unfold rowBits
  apply List.map_congr_left
  intro b _
  unfold swapAdj
  rw [swapV_of_lt hsi]
  unfold swapV
  by_cases hb1 : b = i
  · subst hb1; simp [heq]
  · by_cases hb2 : b = i + 1
    · subst hb2; simp [heq]
    · simp [beq_false_of_ne hb1, beq_false_of_ne hb2]

theorem rowBits_lexLt_of_flip {N i t : Nat} (e : Nat → Nat → Bool)
    (hi : i + 1 < N) (hti : t < i) (hf : e t i = false) (ht : e t (i + 1) = true) :
    LexLt (rowBits N t e) (rowBits N t (swapAdj i e)) := by
  have hsplit : List.range N = List.range i ++ (i :: ((List.range N).drop (i + 1))) := by
    have h1 : List.range N = (List.range N).take i ++ (List.range N).drop i :=
      (List.take_append_drop i (List.range N)).symm
    have htake : (List.range N).take i = List.range i := by
      rw [List.take_range, Nat.min_eq_left (by omega)]
    have hdrop : (List.range N).drop i = i :: (List.range N).drop (i + 1) := by
      have hiN : i < (List.range N).length := by simp; omega
      rw [← List.getElem_cons_drop hiN, List.getElem_range]
    exact h1.trans (by rw [htake, hdrop])
  unfold rowBits
  rw [hsplit, List.map_append, List.map_append, List.map_cons, List.map_cons]
  have hpre : (List.range i).map (e t) = (List.range i).map (swapAdj i e t) := by
    apply List.map_congr_left
    intro b hb
    have hbi : b < i := List.mem_range.mp hb
    unfold swapAdj
    rw [swapV_of_lt hti, swapV_of_lt hbi]
  rw [← hpre]
  apply lexLt_prepend_eq
  have hsw : swapAdj i e t i = true := by
    unfold swapAdj
    rw [swapV_of_lt hti]
    unfold swapV
    simp [ht]
  rw [hf, hsw]
  trivial

theorem stripFrom_lexLt {N i t : Nat} (e : Nat → Nat → Bool)
    (hi : i + 1 < N) (hti : t < i)
    (hagree : ∀ s < t, e s i = e s (i + 1))
    (hf : e t i = false) (ht : e t (i + 1) = true) :
    ∀ (a rem : Nat), a ≤ t → t < a + rem →
      LexLt (stripFrom N e a rem) (stripFrom N (swapAdj i e) a rem)
  | _, 0, hle, hlt => by omega
  | a, rem + 1, hle, hlt => by
    simp only [stripFrom]
    by_cases hat : a = t
    · subst hat
      apply lexLt_append_left
      · simp [rowBits]
      · exact rowBits_lexLt_of_flip e hi hti hf ht
    · have halt : a < t := by omega
      have hrow : rowBits N a e = rowBits N a (swapAdj i e) :=
        rowBits_eq_of_agree e (by omega) (hagree a halt)
      rw [← hrow]
      exact lexLt_prepend_eq _ _ _
        (stripFrom_lexLt e hi hti hagree hf ht (a + 1) rem (by omega) (by omega))

/-- Adjacent prefix lex-leader condition on the `plen × N` top strip. -/
def IsLexLeader (N plen : Nat) (e : Nat → Nat → Bool) : Prop :=
  ∀ i, 1 ≤ i → i + 1 < N →
    ∀ t < min i plen, (∀ s < t, e s i = e s (i + 1)) →
      (e t (i + 1) = false ∨ e t i = true)

theorem exists_first_diff {P : Nat → Prop} :
    ∀ (B : Nat), (∃ t < B, P t) → ∃ t < B, P t ∧ ∀ s < t, ¬ P s
  | 0, ⟨_, ht, _⟩ => by omega
  | B + 1, hex => by
    by_cases hB : ∃ t < B, P t
    · obtain ⟨t, ht, hPt, hmin⟩ := exists_first_diff B hB
      exact ⟨t, by omega, hPt, hmin⟩
    · obtain ⟨t, ht, hPt⟩ := hex
      have hteq : t = B := by
        by_cases hlt : t < B
        · exact absurd ⟨t, hlt, hPt⟩ hB
        · omega
      subst hteq
      exact ⟨t, ht, hPt, fun s hs hPs => hB ⟨s, hs, hPs⟩⟩

/-- **Symmetry Breaking WLOG Theorem**: any book-avoiding symmetric irreflexive
    graph on `N` vertices can be replaced by one satisfying `IsLexLeader N plen`. -/
theorem exists_lexLeader_preserving (m n N plen : Nat) (e : Nat → Nat → Bool)
    (he : IsSymIrrefl N e) (hred : ¬ HasBookB N e true m) (hblue : ¬ HasBookB N e false n) :
    ∃ e' : Nat → Nat → Bool,
      IsSymIrrefl N e' ∧ ¬ HasBookB N e' true m ∧ ¬ HasBookB N e' false n ∧ IsLexLeader N plen e' := by
  let pot (g : Nat → Nat → Bool) : Nat := 2 ^ (plen * N) - bitsToNat (stripBits N plen g)
  suffices hrec : ∀ (d : Nat) (g : Nat → Nat → Bool),
      pot g = d → IsSymIrrefl N g → ¬ HasBookB N g true m → ¬ HasBookB N g false n →
      ∃ e', IsSymIrrefl N e' ∧ ¬ HasBookB N e' true m ∧ ¬ HasBookB N e' false n ∧ IsLexLeader N plen e' by
    exact hrec (pot e) e rfl he hred hblue
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro g hpot hg hgr hgb
    by_cases hlex : IsLexLeader N plen g
    · exact ⟨g, hg, hgr, hgb, hlex⟩
    · -- Extract a violated `i` and minimal `t < min i plen` where `g t i ≠ g t (i + 1)`
      have hviol : ∃ i, 1 ≤ i ∧ i + 1 < N ∧
          ∃ t < min i plen, (∀ s < t, g s i = g s (i + 1)) ∧ g t (i + 1) = true ∧ g t i = false := by
        apply Classical.byContradiction
        intro hno
        apply hlex
        intro i hi1 hi2 t ht hprev
        cases hg1 : g t (i + 1)
        · exact Or.inl rfl
        · cases hg0 : g t i
          · exact absurd ⟨i, hi1, hi2, t, ht, hprev, hg1, hg0⟩ hno
          · exact Or.inr rfl
      obtain ⟨i, _, hi2, t, ht, hprev, hg1, hg0⟩ := hviol
      have hti : t < i := Nat.lt_of_lt_of_le ht (Nat.min_le_left ..)
      have htp : t < plen := Nat.lt_of_lt_of_le ht (Nat.min_le_right ..)
      let g' := swapAdj i g
      have hlexLt : LexLt (stripBits N plen g) (stripBits N plen g') :=
        stripFrom_lexLt g hi2 hti hprev hg0 hg1 0 plen (Nat.zero_le _) (by omega)
      have hlen1 : (stripBits N plen g).length = plen * N := stripFrom_length N g 0 plen
      have hlen2 : (stripBits N plen g').length = plen * N := stripFrom_length N g' 0 plen
      have hvalLt : bitsToNat (stripBits N plen g) < bitsToNat (stripBits N plen g') :=
        bitsToNat_lt_of_lexLt _ _ (hlen1.trans hlen2.symm) hlexLt
      have hvalBd : bitsToNat (stripBits N plen g') < 2 ^ (plen * N) := by
        have := bitsToNat_lt (stripBits N plen g')
        rwa [hlen2] at this
      have hpotLt : pot g' < d := by
        subst hpot
        dsimp only [pot]
        omega
      exact ih (pot g') hpotLt g' rfl
        (swapAdj_symIrrefl hi2 hg)
        (fun hb => hgr (hasBookB_of_swapAdj hi2 hb))
        (fun hb => hgb (hasBookB_of_swapAdj hi2 hb))

/-! ## Bitmask CNF Encoding of Book Avoidance + Lex-Leader -/

theorem clauseSat_mono_left {f : Nat → Bool} {p1 n1 : Nat} (p2 : Nat)
    (h : ClauseSat f (p1, n1)) : ClauseSat f (p1 ||| p2, n1) := by
  obtain ⟨v, ⟨hp, hv⟩ | ⟨hn, hv⟩⟩ := h
  · exact ⟨v, Or.inl ⟨by simp [Nat.testBit_or, hp], hv⟩⟩
  · exact ⟨v, Or.inr ⟨hn, hv⟩⟩

theorem clauseSat_mono_right {f : Nat → Bool} {p1 n1 : Nat} (n2 : Nat)
    (h : ClauseSat f (p1, n1)) : ClauseSat f (p1, n1 ||| n2) := by
  obtain ⟨v, ⟨hp, hv⟩ | ⟨hn, hv⟩⟩ := h
  · exact ⟨v, Or.inl ⟨hp, hv⟩⟩
  · exact ⟨v, Or.inr ⟨by simp [Nat.testBit_or, hn], hv⟩⟩

/-- Clauses enforcing `(∀ s < t, f (va s) = f (vb s)) → (f (vb t) = false ∨ f (va t) = true)`
    using zero auxiliary variables (`2^t` clauses). -/
def eqGuardClauses (N i t : Nat) : Nat → Nat → Nat → List (Nat × Nat)
  | 0, pos, neg => [(pos, neg)]
  | rem + 1, pos, neg =>
    let s := t - (rem + 1)
    let m := (1 <<< edgeVar N s i) ||| (1 <<< edgeVar N s (i + 1))
    eqGuardClauses N i t rem (pos ||| m) neg ++
    eqGuardClauses N i t rem pos (neg ||| m)

theorem eqGuardClauses_all_mono {f : Nat → Bool} (N i t : Nat) :
    ∀ (rem pos neg : Nat), ClauseSat f (pos, neg) →
      ∀ c ∈ eqGuardClauses N i t rem pos neg, ClauseSat f c
  | 0, pos, neg, hbase, c, hc => by
    simp [eqGuardClauses] at hc; subst hc; exact hbase
  | rem + 1, pos, neg, hbase, c, hc => by
    simp only [eqGuardClauses, List.mem_append] at hc
    rcases hc with hc | hc
    · exact eqGuardClauses_all_mono N i t rem _ neg (clauseSat_mono_left _ hbase) c hc
    · exact eqGuardClauses_all_mono N i t rem pos _ (clauseSat_mono_right _ hbase) c hc

theorem eqGuardClauses_sat {f : Nat → Bool} (N i t : Nat)
    (himp : (∀ s < t, f (edgeVar N s i) = f (edgeVar N s (i + 1))) →
      (f (edgeVar N t (i + 1)) = false ∨ f (edgeVar N t i) = true)) :
    ∀ (rem : Nat), rem ≤ t →
      ∀ (pos neg : Nat),
        f (edgeVar N t (i + 1)) = true → f (edgeVar N t i) = false →
        (∀ s, s < t - rem → f (edgeVar N s i) = f (edgeVar N s (i + 1))) →
        ∀ c ∈ eqGuardClauses N i t rem (pos ||| (1 <<< edgeVar N t i)) (neg ||| (1 <<< edgeVar N t (i + 1))),
          ClauseSat f c
  | 0, _, pos, neg, hbt, hat, hall, c, hc => by
    have hor := himp (by simpa using hall)
    rcases hor with hf | ht
    · simp [hbt] at hf
    · simp [hat] at ht
  | rem + 1, hle, pos, neg, hbt, hat, hall, c, hc => by
    let s := t - (rem + 1)
    let va := edgeVar N s i
    let vb := edgeVar N s (i + 1)
    simp only [eqGuardClauses, List.mem_append] at hc
    by_cases hfeq : f va = f vb
    · have hall' : ∀ s' < t - rem, f (edgeVar N s' i) = f (edgeVar N s' (i + 1)) := by
        intro s' hs'
        by_cases hlt : s' < t - (rem + 1)
        · exact hall s' hlt
        · have heq : s' = s := by omega
          subst heq; exact hfeq
      rcases hc with hc | hc
      · have hrw : (pos ||| (1 <<< edgeVar N t i)) ||| ((1 <<< va) ||| (1 <<< vb)) =
            (pos ||| ((1 <<< va) ||| (1 <<< vb))) ||| (1 <<< edgeVar N t i) := by
          apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_or, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
        rw [hrw] at hc
        exact eqGuardClauses_sat N i t himp rem (by omega) _ neg hbt hat hall' c hc
      · have hrw : (neg ||| (1 <<< edgeVar N t (i + 1))) ||| ((1 <<< va) ||| (1 <<< vb)) =
            (neg ||| ((1 <<< va) ||| (1 <<< vb))) ||| (1 <<< edgeVar N t (i + 1)) := by
          apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_or, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
        rw [hrw] at hc
        exact eqGuardClauses_sat N i t himp rem (by omega) pos _ hbt hat hall' c hc
    · rcases hc with hc | hc
      · apply eqGuardClauses_all_mono N i t rem _ _ ?_ c hc
        cases hva : f va <;> cases hvb : f vb
        · exact absurd (hva.trans hvb.symm) hfeq
        · refine ⟨vb, Or.inl ⟨?_, hvb⟩⟩
          change ((pos ||| (1 <<< edgeVar N t i)) ||| ((1 <<< va) ||| (1 <<< vb))).testBit vb = true
          simp [Nat.testBit_or, shiftLeft_one_eq_two_pow, Nat.testBit_two_pow_self]
        · refine ⟨va, Or.inl ⟨?_, hva⟩⟩
          change ((pos ||| (1 <<< edgeVar N t i)) ||| ((1 <<< va) ||| (1 <<< vb))).testBit va = true
          simp [Nat.testBit_or, shiftLeft_one_eq_two_pow, Nat.testBit_two_pow_self]
        · exact absurd (hva.trans hvb.symm) hfeq
      · apply eqGuardClauses_all_mono N i t rem _ _ ?_ c hc
        cases hva : f va <;> cases hvb : f vb
        · exact absurd (hva.trans hvb.symm) hfeq
        · refine ⟨va, Or.inr ⟨?_, hva⟩⟩
          change ((neg ||| (1 <<< edgeVar N t (i + 1))) ||| ((1 <<< va) ||| (1 <<< vb))).testBit va = true
          simp [Nat.testBit_or, shiftLeft_one_eq_two_pow, Nat.testBit_two_pow_self]
        · refine ⟨vb, Or.inr ⟨?_, hvb⟩⟩
          change ((neg ||| (1 <<< edgeVar N t (i + 1))) ||| ((1 <<< va) ||| (1 <<< vb))).testBit vb = true
          simp [Nat.testBit_or, shiftLeft_one_eq_two_pow, Nat.testBit_two_pow_self]
        · exact absurd (hva.trans hvb.symm) hfeq

def lexLeaderClauses (N plen : Nat) : List (Nat × Nat) :=
  ((List.range N).filter (fun i => decide (1 ≤ i ∧ i + 1 < N))).flatMap fun i =>
    (List.range (min i plen)).flatMap fun t =>
      eqGuardClauses N i t t (1 <<< edgeVar N t i) (1 <<< edgeVar N t (i + 1))

theorem lexLeaderClauses_sat {N plen : Nat} {e : Nat → Nat → Bool}
    (hsym : ∀ x y, e x y = e y x) (hlex : IsLexLeader N plen e) :
    ∀ c ∈ lexLeaderClauses N plen, ClauseSat (valOfGraph N e) c := by
  intro c hc
  simp only [lexLeaderClauses, List.mem_flatMap, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at hc
  obtain ⟨i, ⟨_, hi1, hi2⟩, t, ht, hc⟩ := hc
  have hti : t < N := by omega
  have hiN : i < N := by omega
  have hi1N : i + 1 < N := hi2
  by_cases hbt : valOfGraph N e (edgeVar N t (i + 1)) = false
  · exact eqGuardClauses_all_mono N i t t _ _
      ⟨edgeVar N t (i + 1), Or.inr ⟨by simp [shiftLeft_one_eq_two_pow, Nat.testBit_two_pow_self], hbt⟩⟩ c hc
  · by_cases hat : valOfGraph N e (edgeVar N t i) = true
    · exact eqGuardClauses_all_mono N i t t _ _
        ⟨edgeVar N t i, Or.inl ⟨by simp [shiftLeft_one_eq_two_pow, Nat.testBit_two_pow_self], hat⟩⟩ c hc
    · have hbt' : valOfGraph N e (edgeVar N t (i + 1)) = true := by
        cases h : valOfGraph N e (edgeVar N t (i + 1)) <;> simp_all
      have hat' : valOfGraph N e (edgeVar N t i) = false := by
        cases h : valOfGraph N e (edgeVar N t i) <;> simp_all
      have himp : (∀ s < t, valOfGraph N e (edgeVar N s i) = valOfGraph N e (edgeVar N s (i + 1))) →
          (valOfGraph N e (edgeVar N t (i + 1)) = false ∨ valOfGraph N e (edgeVar N t i) = true) := by
        intro hall
        have hall' : ∀ s < t, e s i = e s (i + 1) := by
          intro s hs
          have hsN : s < N := by omega
          have := hall s hs
          rwa [valOfGraph_edgeVar hsym hsN hiN, valOfGraph_edgeVar hsym hsN hi1N] at this
        rcases hlex i hi1 hi2 t ht hall' with hf0 | ht0
        · exact Or.inl (by rw [valOfGraph_edgeVar hsym hti hi1N, hf0])
        · exact Or.inr (by rw [valOfGraph_edgeVar hsym hti hiN, ht0])
      have h0 : 1 <<< edgeVar N t i = 0 ||| (1 <<< edgeVar N t i) := by simp
      have h1 : 1 <<< edgeVar N t (i + 1) = 0 ||| (1 <<< edgeVar N t (i + 1)) := by simp
      rw [h0, h1] at hc
      exact eqGuardClauses_sat N i t himp t (Nat.le_refl t) 0 0 hbt' hat' (by simp) c hc

/-- Bitmask of all edges `(u, v)` and `(u, w), (v, w)` for `w ∈ ws`. -/
def bookEdgeMask (N u v : Nat) (ws : List Nat) : Nat :=
  ws.foldl (fun acc w => acc ||| (1 <<< edgeVar N u w) ||| (1 <<< edgeVar N v w))
    (1 <<< edgeVar N u v)

theorem testBit_foldl_book (N u v : Nat) :
    ∀ (ws : List Nat) (init : Nat),
      (init.testBit (edgeVar N u v) = true →
        (ws.foldl (fun acc w => acc ||| (1 <<< edgeVar N u w) ||| (1 <<< edgeVar N v w)) init).testBit (edgeVar N u v) = true) ∧
      (∀ w ∈ ws,
        (ws.foldl (fun acc w => acc ||| (1 <<< edgeVar N u w) ||| (1 <<< edgeVar N v w)) init).testBit (edgeVar N u w) = true ∧
        (ws.foldl (fun acc w => acc ||| (1 <<< edgeVar N u w) ||| (1 <<< edgeVar N v w)) init).testBit (edgeVar N v w) = true)
  | [], _ => ⟨id, nofun⟩
  | w0 :: ws, init => by
    have mono : ∀ (l : List Nat) (a k : Nat), a.testBit k = true →
        (l.foldl (fun acc w => acc ||| (1 <<< edgeVar N u w) ||| (1 <<< edgeVar N v w)) a).testBit k = true := by
      intro l
      induction l with
      | nil => intro a k h; exact h
      | cons x xs ih =>
        intro a k h
        apply ih
        simp [Nat.testBit_or, h]
    have ih := testBit_foldl_book N u v ws (init ||| (1 <<< edgeVar N u w0) ||| (1 <<< edgeVar N v w0))
    refine ⟨fun h => ih.1 (by simp [Nat.testBit_or, h]), ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hmem
    · exact ⟨mono ws _ _ (by simp [Nat.testBit_or, shiftLeft_one_eq_two_pow, Nat.testBit_two_pow_self]),
             mono ws _ _ (by simp [Nat.testBit_or, shiftLeft_one_eq_two_pow, Nat.testBit_two_pow_self])⟩
    · exact ih.2 w hmem

theorem bookEdgeMask_uv (N u v : Nat) (ws : List Nat) :
    (bookEdgeMask N u v ws).testBit (edgeVar N u v) = true :=
  (testBit_foldl_book N u v ws _).1 (by simp [shiftLeft_one_eq_two_pow, Nat.testBit_two_pow_self])

theorem bookEdgeMask_w (N u v : Nat) (ws : List Nat) {w : Nat} (hw : w ∈ ws) :
    (bookEdgeMask N u v ws).testBit (edgeVar N u w) = true ∧
    (bookEdgeMask N u v ws).testBit (edgeVar N v w) = true :=
  (testBit_foldl_book N u v ws _).2 w hw

def bookForbidGroups (m n N : Nat) : List (List (Nat × Nat)) :=
  let subsM := subsets N m
  let subsN := subsets N n
  (List.range N).flatMap fun u =>
    ((List.range N).filter (fun v => decide (u < v))).map fun v =>
      let redCls := (subsM.filter (fun ws => !ws.contains u && !ws.contains v)).map
        fun ws => (0, bookEdgeMask N u v ws)
      let blueCls := (subsN.filter (fun ws => !ws.contains u && !ws.contains v)).map
        fun ws => (bookEdgeMask N u v ws, 0)
      redCls ++ blueCls

/-- Full symmetry-broken CNF encoding of `R(B_m, B_n) > N`, structured as small
    clause groups so kernel loading stays shallow (`maxRecDepth` safe). -/
def encodeBookRamseyGroups (m n N plen : Nat) : List (List (Nat × Nat)) :=
  lexLeaderClauses N plen :: bookForbidGroups m n N

theorem bookForbidGroups_sat {m n N : Nat} {e : Nat → Nat → Bool}
    (hsym : ∀ x y, e x y = e y x)
    (hred : ¬ HasBookB N e true m) (hblue : ¬ HasBookB N e false n) :
    ∀ g ∈ bookForbidGroups m n N, ∀ c ∈ g, ClauseSat (valOfGraph N e) c := by
  intro g hg c hc
  simp only [bookForbidGroups, List.mem_flatMap, List.mem_filter, List.mem_range,
    decide_eq_true_eq, List.mem_map] at hg
  obtain ⟨u, hu, v, ⟨hv, huv⟩, rfl⟩ := hg
  simp only [List.mem_append, List.mem_map, List.mem_filter] at hc
  rcases hc with ⟨ws, ⟨hws, hnotuv⟩, rfl⟩ | ⟨ws, ⟨hws, hnotuv⟩, rfl⟩
  · rw [Bool.and_eq_true] at hnotuv
    obtain ⟨hnotu, hnotv⟩ := hnotuv
    obtain ⟨hlen, hbound, hnd⟩ := subsets_valid N m ws hws
    apply Classical.byContradiction
    intro hncs
    apply hred
    refine ⟨u, v, hu, hv, by omega, ?_, ws, hlen, hnd, ?_⟩
    · cases heuv : e u v
      · exfalso; apply hncs
        refine ⟨edgeVar N u v, Or.inr ⟨bookEdgeMask_uv N u v ws, ?_⟩⟩
        rw [valOfGraph_edgeVar hsym hu hv, heuv]
      · rfl
    · intro w hw
      have hwu : w ≠ u := by intro rfl; simp [hw] at hnotu
      have hwv : w ≠ v := by intro rfl; simp [hw] at hnotv
      have hwN : w < N := hbound w hw
      refine ⟨hwN, hwu, hwv, ?_, ?_⟩
      · cases heuw : e u w
        · exfalso; apply hncs
          refine ⟨edgeVar N u w, Or.inr ⟨(bookEdgeMask_w N u v ws hw).1, ?_⟩⟩
          rw [valOfGraph_edgeVar hsym hu hwN, heuw]
        · rfl
      · cases hevw : e v w
        · exfalso; apply hncs
          refine ⟨edgeVar N v w, Or.inr ⟨(bookEdgeMask_w N u v ws hw).2, ?_⟩⟩
          rw [valOfGraph_edgeVar hsym hv hwN, hevw]
        · rfl
  · rw [Bool.and_eq_true] at hnotuv
    obtain ⟨hnotu, hnotv⟩ := hnotuv
    obtain ⟨hlen, hbound, hnd⟩ := subsets_valid N n ws hws
    apply Classical.byContradiction
    intro hncs
    apply hblue
    refine ⟨u, v, hu, hv, by omega, ?_, ws, hlen, hnd, ?_⟩
    · cases heuv : e u v
      · rfl
      · exfalso; apply hncs
        refine ⟨edgeVar N u v, Or.inl ⟨bookEdgeMask_uv N u v ws, ?_⟩⟩
        rw [valOfGraph_edgeVar hsym hu hv, heuv]
    · intro w hw
      have hwu : w ≠ u := by intro rfl; simp [hw] at hnotu
      have hwv : w ≠ v := by intro rfl; simp [hw] at hnotv
      have hwN : w < N := hbound w hw
      refine ⟨hwN, hwu, hwv, ?_, ?_⟩
      · cases heuw : e u w
        · rfl
        · exfalso; apply hncs
          refine ⟨edgeVar N u w, Or.inl ⟨(bookEdgeMask_w N u v ws hw).1, ?_⟩⟩
          rw [valOfGraph_edgeVar hsym hu hwN, heuw]
      · cases hevw : e v w
        · rfl
        · exfalso; apply hncs
          refine ⟨edgeVar N v w, Or.inl ⟨(bookEdgeMask_w N u v ws hw).2, ?_⟩⟩
          rw [valOfGraph_edgeVar hsym hv hwN, hevw]

/-- **Main Soundness Theorem for Symmetry-Broken Book Ramsey Encoding**:
    if `checkUnsatGroups (encodeBookRamseyGroups m n N plen) usedMask blocks = true`,
    then `UpperPortable m n N` (`R(B_m, B_n) ≤ N`). -/
theorem bookRamseyUpper_of_unsat (m n N plen : Nat) (usedMask : Nat) (blocks : List (List Nat))
    (hchk : checkUnsatGroups (encodeBookRamseyGroups m n N plen) usedMask blocks = true) :
    UpperPortable m n N := by
  have hunsat := checkUnsatGroups_sound (encodeBookRamseyGroups m n N plen) usedMask blocks hchk
  intro e he
  apply Classical.byContradiction
  intro hnor
  have hred : ¬ HasBookB N e true m := fun h => hnor (Or.inl h)
  have hblue : ¬ HasBookB N e false n := fun h => hnor (Or.inr h)
  obtain ⟨e', he', hred', hblue', hlex'⟩ :=
    exists_lexLeader_preserving m n N plen e he hred hblue
  refine hunsat (valOfGraph N e') ?_
  intro g hg c hc
  simp only [encodeBookRamseyGroups, List.mem_cons] at hg
  rcases hg with rfl | hg
  · exact lexLeaderClauses_sat he'.1 hlex' c hc
  · exact bookForbidGroups_sat he'.1 hred' hblue' g hg c hc

end BookRamseySAT
