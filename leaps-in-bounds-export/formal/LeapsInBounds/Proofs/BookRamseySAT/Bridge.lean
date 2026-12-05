import LeapsInBounds.Statements.BookRamsey
import LeapsInBounds.Proofs.BookRamseySAT.BookRamseyProofs

/-!
  # Bridge to `LeapsInBounds.BookRamsey.UpperBound`

  Connects `BookRamseySAT.UpperPortable m n N` (proved via `KernelRUP` +
  verified lex-leader symmetry breaking with zero `native_decide`) to the
  trusted statement `LeapsInBounds.BookRamsey.UpperBound m n N`.
-/

namespace LeapsInBounds.Proofs.BookRamseySAT

open LeapsInBounds.BookRamsey
open _root_.BookRamseySAT _root_.BookRamseyProofs

noncomputable def edgeOf {N : ℕ} (G : SimpleGraph (Fin N)) (x y : ℕ) : Bool := by
  classical
  exact if hx : x < N then if hy : y < N then decide (G.Adj ⟨x, hx⟩ ⟨y, hy⟩) else false else false

theorem edgeOf_symIrrefl {N : ℕ} (G : SimpleGraph (Fin N)) :
    IsSymIrrefl N (edgeOf G) := by
  classical
  refine ⟨?_, ?_⟩
  · intro x y
    by_cases hx : x < N <;> by_cases hy : y < N <;> simp [edgeOf, hx, hy, SimpleGraph.adj_comm]
  · intro x hx
    simp [edgeOf, hx, G.loopless]

theorem edgeOf_true {N : ℕ} {G : SimpleGraph (Fin N)} (x y : Fin N) :
    edgeOf G x y = true ↔ G.Adj x y := by
  classical
  simp [edgeOf, x.isLt, y.isLt]

theorem edgeOf_false {N : ℕ} {G : SimpleGraph (Fin N)} (x y : Fin N) :
    edgeOf G x y = false ↔ ¬ G.Adj x y := by
  classical
  simp [edgeOf, x.isLt, y.isLt]

theorem embed_hasBook {N k : ℕ} (G H : SimpleGraph (Fin N)) (c : Bool)
    (hrel : ∀ x y : Fin N, x ≠ y → edgeOf G x y = c → H.Adj x y)
    (hbook : HasBookB N (edgeOf G) c k) : HasBook H k := by
  classical
  obtain ⟨u, v, hu, hv, huv, heuv, ws, hlen, hnd, hws⟩ := hbook
  let U : Fin N := ⟨u, hu⟩
  let V : Fin N := ⟨v, hv⟩
  let S : Finset (Fin N) := Finset.univ.filter (fun w : Fin N => w.val ∈ ws)
  have himg : S.image Fin.val = ws.toFinset := by
    ext w
    constructor
    · intro hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
    · intro hw
      have hm := List.mem_toFinset.mp hw
      have hwN := (hws w hm).1
      exact Finset.mem_image.mpr ⟨⟨w, hwN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
  have hcard : S.card = k := by
    calc S.card
        = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
      _ = ws.toFinset.card := congrArg Finset.card himg
      _ = ws.length := List.toFinset_card_of_nodup hnd
      _ = k := hlen
  refine ⟨U, V, hrel U V (fun h => huv (congrArg Fin.val h)) heuv, S, hcard, ?_⟩
  intro w hw
  obtain ⟨_, hwu, hwv, heuw, hevw⟩ := hws w.val (Finset.mem_filter.mp hw).2
  exact ⟨hrel U w (fun h => hwu (congrArg Fin.val h.symm)) heuw,
         hrel V w (fun h => hwv (congrArg Fin.val h.symm)) hevw⟩

theorem toOfficial {m n N : ℕ} (h : UpperPortable m n N) : UpperBound m n N := by
  intro G
  rcases h (edgeOf G) (edgeOf_symIrrefl G) with hred | hblue
  · exact Or.inl (embed_hasBook G G true (fun x y _ hx => (edgeOf_true x y).mp hx) hred)
  · exact Or.inr (embed_hasBook G Gᶜ false
      (fun x y hne hx => ⟨hne, (edgeOf_false x y).mp hx⟩) hblue)

theorem book_ramsey_1_1_upper : LeapsInBounds.BookRamsey.UpperBound 1 1 6 :=
  toOfficial upper_portable_1_1

theorem book_ramsey_1_2_upper : LeapsInBounds.BookRamsey.UpperBound 1 2 7 :=
  toOfficial upper_portable_1_2

theorem book_ramsey_2_2_upper : LeapsInBounds.BookRamsey.UpperBound 2 2 10 :=
  toOfficial upper_portable_2_2

theorem book_ramsey_2_3_upper : LeapsInBounds.BookRamsey.UpperBound 2 3 11 :=
  toOfficial upper_portable_2_3

end LeapsInBounds.Proofs.BookRamseySAT
