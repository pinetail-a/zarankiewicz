/-!
  # Dependency-Free Pure-Kernel Bitmask RUP Checker (`KernelRUP`)

  Designed specifically for **Leaps in Bounds** (`leapsinbounds.org`) and any
  Lean 4 environment that forbids `native_decide` (`Lean.ofReduceBool`), runs
  `Kernel.Environment.replay` with default `maxRecDepth`, and allows only the
  three standard axioms `[propext, Classical.choice, Quot.sound]`.

  Key algorithmic features:
  1. **Zero external dependencies**: uses only Lean 4 core (`Init`).
  2. **GMP Bitmask Clauses**: `< 256` variables represented as `(pos, neg : Nat)`
     bitmasks for `O(1)` unit propagation inside the Lean kernel.
  3. **Compacting Binary Trie Clause DB**: `O(log M)` lookup, insertion, and
     deletion up to `2^20` clause IDs.
  4. **Shallow-Stack Grouped Loading & Blocked Execution**: loads formulas as
     `List (List (Nat × Nat))` groups and executes proofs in 64-step blocks so
     the kernel recursion depth stays `< 700` even on 50,000-token proofs.
-/

namespace KernelRUP

/-! ## Semantics of Bitmask Clauses -/

def ClauseSat (f : Nat → Bool) (c : Nat × Nat) : Prop :=
  ∃ v, (c.1.testBit v = true ∧ f v = true) ∨ (c.2.testBit v = true ∧ f v = false)

def GroupFormulaSat (f : Nat → Bool) (groups : List (List (Nat × Nat))) : Prop :=
  ∀ g ∈ groups, ∀ c ∈ g, ClauseSat f c

def UnsatGroups (groups : List (List (Nat × Nat))) : Prop :=
  ∀ f : Nat → Bool, ¬ GroupFormulaSat f groups

theorem not_clauseSat_empty (f : Nat → Bool) : ¬ ClauseSat f (0, 0) := by
  intro ⟨v, h⟩
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ <;> simp [Nat.zero_testBit] at ht

def Holds (f : Nat → Bool) (tMask fMask : Nat) : Prop :=
  (∀ v, tMask.testBit v = true → f v = true) ∧
  (∀ v, fMask.testBit v = true → f v = false)

theorem holds_of_not_clauseSat {f : Nat → Bool} {c : Nat × Nat}
    (h : ¬ ClauseSat f c) : Holds f c.2 c.1 := by
  refine ⟨?_, ?_⟩
  · intro v hv
    cases hfv : f v
    · exact absurd ⟨v, Or.inr ⟨hv, hfv⟩⟩ h
    · rfl
  · intro v hv
    cases hfv : f v
    · rfl
    · exact absurd ⟨v, Or.inl ⟨hv, hfv⟩⟩ h

/-! ## Compacting Binary Trie for Clause Database -/

inductive ClauseTrie where
  | leaf
  | node (val : Option (Nat × Nat)) (even odd : ClauseTrie)

def mkNode (val : Option (Nat × Nat)) (l r : ClauseTrie) : ClauseTrie :=
  match val, l, r with
  | none, .leaf, .leaf => .leaf
  | _, _, _ => .node val l r

def trieGet : Nat → ClauseTrie → Nat → Option (Nat × Nat)
  | _, .leaf, _ => none
  | 0, .node val _ _, _ => val
  | d + 1, .node val l r, k =>
    if k == 0 then val
    else if (k &&& 1) == 0 then trieGet d l (k >>> 1)
    else trieGet d r (k >>> 1)

def trieSet : Nat → ClauseTrie → Nat → Option (Nat × Nat) → ClauseTrie
  | 0, .leaf, _, v => mkNode v .leaf .leaf
  | 0, .node _ l r, _, v => mkNode v l r
  | d + 1, .leaf, k, v =>
    if k == 0 then mkNode v .leaf .leaf
    else if (k &&& 1) == 0 then mkNode none (trieSet d .leaf (k >>> 1) v) .leaf
    else mkNode none .leaf (trieSet d .leaf (k >>> 1) v)
  | d + 1, .node val l r, k, v =>
    if k == 0 then mkNode v l r
    else if (k &&& 1) == 0 then mkNode val (trieSet d l (k >>> 1) v) r
    else mkNode val l (trieSet d r (k >>> 1) v)

def OptSat (f : Nat → Bool) : Option (Nat × Nat) → Prop
  | none => True
  | some c => ClauseSat f c

def TrieSat (f : Nat → Bool) : ClauseTrie → Prop
  | .leaf => True
  | .node none l r => TrieSat f l ∧ TrieSat f r
  | .node (some c) l r => ClauseSat f c ∧ TrieSat f l ∧ TrieSat f r

theorem trieSat_mkNode {f : Nat → Bool} (val : Option (Nat × Nat)) (l r : ClauseTrie)
    (hv : OptSat f val) (hl : TrieSat f l) (hr : TrieSat f r) :
    TrieSat f (mkNode val l r) := by
  unfold mkNode
  split
  · trivial
  · cases val with
    | none => exact ⟨hl, hr⟩
    | some _ => exact ⟨hv, hl, hr⟩

theorem trieGet_sat {f : Nat → Bool} :
    ∀ (d : Nat) (t : ClauseTrie) (k : Nat) (c : Nat × Nat),
      TrieSat f t → trieGet d t k = some c → ClauseSat f c
  | _, .leaf, _, _, _, hget => by simp [trieGet] at hget
  | 0, .node none _ _, _, _, _, hget => by simp [trieGet] at hget
  | 0, .node (some c') _ _, _, c, hsat, hget => by
    simp [trieGet] at hget
    subst hget
    exact hsat.1
  | d + 1, .node val l r, k, c, hsat, hget => by
    simp only [trieGet] at hget
    split at hget
    · cases val with
      | none => simp at hget
      | some c' =>
        simp at hget
        subst hget
        exact hsat.1
    · split at hget
      · cases val with
        | none => exact trieGet_sat d l (k >>> 1) c hsat.1 hget
        | some _ => exact trieGet_sat d l (k >>> 1) c hsat.2.1 hget
      · cases val with
        | none => exact trieGet_sat d r (k >>> 1) c hsat.2 hget
        | some _ => exact trieGet_sat d r (k >>> 1) c hsat.2.2 hget

theorem trieSet_sat {f : Nat → Bool} :
    ∀ (d : Nat) (t : ClauseTrie) (k : Nat) (val : Option (Nat × Nat)),
      TrieSat f t → OptSat f val → TrieSat f (trieSet d t k val)
  | 0, .leaf, _, val, _, hv => trieSat_mkNode val .leaf .leaf hv trivial trivial
  | 0, .node none l r, _, val, hsat, hv => trieSat_mkNode val l r hv hsat.1 hsat.2
  | 0, .node (some _) l r, _, val, hsat, hv => trieSat_mkNode val l r hv hsat.2.1 hsat.2.2
  | d + 1, .leaf, k, val, _, hv => by
    simp only [trieSet]
    split
    · exact trieSat_mkNode val .leaf .leaf hv trivial trivial
    · split
      · exact trieSat_mkNode none _ .leaf trivial (trieSet_sat d .leaf (k >>> 1) val trivial hv) trivial
      · exact trieSat_mkNode none .leaf _ trivial trivial (trieSet_sat d .leaf (k >>> 1) val trivial hv)
  | d + 1, .node old l r, k, val, hsat, hv => by
    have ⟨hold, hl, hr⟩ : OptSat f old ∧ TrieSat f l ∧ TrieSat f r := by
      cases old with
      | none => exact ⟨trivial, hsat.1, hsat.2⟩
      | some _ => exact ⟨hsat.1, hsat.2.1, hsat.2.2⟩
    simp only [trieSet]
    split
    · exact trieSat_mkNode val l r hv hl hr
    · split
      · exact trieSat_mkNode old _ r hold (trieSet_sat d l (k >>> 1) val hl hv) hr
      · exact trieSat_mkNode old l _ hold hl (trieSet_sat d r (k >>> 1) val hr hv)

/-- Spine-forcing guard: evaluates every node and `(pos, neg)` bitmask of `ClauseTrie`
    to WHNF between groups/blocks so lazy thunks never accumulate past `maxRecDepth`. -/
def forceTrie : ClauseTrie → Bool
  | .leaf => true
  | .node none l r => forceTrie l && forceTrie r
  | .node (some (p, n)) l r => (p == p) && (n == n) && forceTrie l && forceTrie r

def loadGroup (usedMask : Nat) : List (Nat × Nat) → Nat → ClauseTrie → Nat × ClauseTrie
  | [], id, db => (id, db)
  | c :: cs, id, db =>
    let db' := if usedMask.testBit id then trieSet 20 db id (some c) else db
    loadGroup usedMask cs (id + 1) db'

def loadGroups (usedMask : Nat) : List (List (Nat × Nat)) → Nat → Nat → ClauseTrie → Option ClauseTrie
  | [], _, _, db => some db
  | g :: gs, idx, id, db =>
    let res := loadGroup usedMask g id db
    if ((idx &&& 7) != 7 || forceTrie res.2) && (res.1 == res.1) then
      loadGroups usedMask gs (idx + 1) res.1 res.2
    else none

theorem loadGroup_sat {f : Nat → Bool} (usedMask : Nat) :
    ∀ (g : List (Nat × Nat)) (id : Nat) (db : ClauseTrie),
      (∀ c ∈ g, ClauseSat f c) → TrieSat f db → TrieSat f (loadGroup usedMask g id db).2
  | [], _, _, _, hdb => hdb
  | c :: cs, id, db, hg, hdb => by
    simp only [loadGroup]
    apply loadGroup_sat usedMask cs (id + 1) _ (fun c' hm => hg c' (List.mem_cons_of_mem c hm))
    split
    · exact trieSet_sat 20 db id (some c) hdb (hg c (List.mem_cons_self ..))
    · exact hdb

theorem loadGroups_sat {f : Nat → Bool} (usedMask : Nat) :
    ∀ (gs : List (List (Nat × Nat))) (idx id : Nat) (db dbOut : ClauseTrie),
      GroupFormulaSat f gs → TrieSat f db → loadGroups usedMask gs idx id db = some dbOut → TrieSat f dbOut
  | [], _, _, _, _, _, hdb, h => by simp [loadGroups] at h; subst h; exact hdb
  | g :: gs, idx, id, db, dbOut, hgs, hdb, h => by
    simp only [loadGroups] at h
    split at h
    · exact loadGroups_sat usedMask gs (idx + 1) (loadGroup usedMask g id db).1 (loadGroup usedMask g id db).2 dbOut
        (fun g' hm => hgs g' (List.mem_cons_of_mem g hm))
        (loadGroup_sat usedMask g id db (hgs g (List.mem_cons_self ..)) hdb) h
    · simp at h

/-! ## Non-Recursive O(1) Bit Index & Bitmask RUP Check -/

def bitIndex256 (x : Nat) : Nat :=
  let (x, b) := if x ≥ (1 <<< 128) then (x >>> 128, 128) else (x, 0)
  let (x, b) := if x ≥ (1 <<< 64)  then (x >>> 64,  b + 64) else (x, b)
  let (x, b) := if x ≥ (1 <<< 32)  then (x >>> 32,  b + 32) else (x, b)
  let (x, b) := if x ≥ (1 <<< 16)  then (x >>> 16,  b + 16) else (x, b)
  let (x, b) := if x ≥ (1 <<< 8)   then (x >>> 8,   b + 8)  else (x, b)
  let (x, b) := if x ≥ (1 <<< 4)   then (x >>> 4,   b + 4)  else (x, b)
  let (x, b) := if x ≥ (1 <<< 2)   then (x >>> 2,   b + 2)  else (x, b)
  if x ≥ 2 then b + 1 else b

theorem testBit_diff (x y v : Nat) :
    (x ^^^ (x &&& y)).testBit v = (x.testBit v && !y.testBit v) := by
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit v <;> cases y.testBit v <;> rfl

theorem shiftLeft_one_eq_two_pow (u : Nat) : (1 <<< u) = 2 ^ u := by
  simp [Nat.shiftLeft_eq]

def rupCheckHints (db : ClauseTrie) : List Nat → Nat → Nat → Bool
  | [], _, _ => false
  | id :: ids, tMask, fMask =>
    match trieGet 20 db id with
    | none => false
    | some (pos, neg) =>
      let rp := pos ^^^ (pos &&& fMask)
      let rn := neg ^^^ (neg &&& tMask)
      if rp == 0 && rn == 0 then
        true
      else if rn == 0 then
        let u := bitIndex256 rp
        if rp == (1 <<< u) then
          rupCheckHints db ids (tMask ||| (1 <<< u)) fMask
        else false
      else if rp == 0 then
        let u := bitIndex256 rn
        if rn == (1 <<< u) then
          rupCheckHints db ids tMask (fMask ||| (1 <<< u))
        else false
      else false

theorem rupCheckHints_sound {f : Nat → Bool} {db : ClauseTrie} (hdb : TrieSat f db) :
    ∀ (ids : List Nat) (tMask fMask : Nat),
      Holds f tMask fMask → rupCheckHints db ids tMask fMask = true → False
  | [], _, _, _, hchk => by simp [rupCheckHints] at hchk
  | id :: ids, tMask, fMask, hholds, hchk => by
    simp only [rupCheckHints] at hchk
    cases hget : trieGet 20 db id with
    | none => simp [hget] at hchk
    | some cn =>
      rcases cn with ⟨pos, neg⟩
      simp only [hget] at hchk
      have hcsat : ClauseSat f (pos, neg) := trieGet_sat 20 db id (pos, neg) hdb hget
      have hrem : (∃ v, (pos ^^^ (pos &&& fMask)).testBit v = true ∧ f v = true) ∨
                  (∃ v, (neg ^^^ (neg &&& tMask)).testBit v = true ∧ f v = false) := by
        obtain ⟨v, ⟨hp, hfv⟩ | ⟨hn, hfv⟩⟩ := hcsat
        · refine Or.inl ⟨v, ?_, hfv⟩
          rw [testBit_diff, hp]
          cases hfm : fMask.testBit v
          · rfl
          · have := hholds.2 v hfm; simp [this] at hfv
        · refine Or.inr ⟨v, ?_, hfv⟩
          rw [testBit_diff, hn]
          cases htm : tMask.testBit v
          · rfl
          · have := hholds.1 v htm; simp [this] at hfv
      split at hchk
      · next hzero =>
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hzero
        rcases hrem with ⟨v, hv, _⟩ | ⟨v, hv, _⟩
        · rw [hzero.1, Nat.zero_testBit] at hv; simp at hv
        · rw [hzero.2, Nat.zero_testBit] at hv; simp at hv
      · split at hchk
        · next hrn0 =>
          rw [beq_iff_eq] at hrn0
          split at hchk
          · next hrp =>
            rw [beq_iff_eq, shiftLeft_one_eq_two_pow] at hrp
            let u := bitIndex256 (pos ^^^ (pos &&& fMask))
            have hfu : f u = true := by
              rcases hrem with ⟨v, hv, hfv⟩ | ⟨v, hv, _⟩
              · rw [hrp, Nat.testBit_two_pow, decide_eq_true_eq] at hv
                subst hv; exact hfv
              · rw [hrn0, Nat.zero_testBit] at hv; simp at hv
            have hholds' : Holds f (tMask ||| (1 <<< u)) fMask := by
              refine ⟨?_, hholds.2⟩
              intro w hw
              rw [shiftLeft_one_eq_two_pow, Nat.testBit_or, Nat.testBit_two_pow,
                  Bool.or_eq_true, decide_eq_true_eq] at hw
              rcases hw with hw | rfl
              · exact hholds.1 w hw
              · exact hfu
            exact rupCheckHints_sound hdb ids _ fMask hholds' hchk
          · simp at hchk
        · split at hchk
          · next hrp0 =>
            rw [beq_iff_eq] at hrp0
            split at hchk
            · next hrn =>
              rw [beq_iff_eq, shiftLeft_one_eq_two_pow] at hrn
              let u := bitIndex256 (neg ^^^ (neg &&& tMask))
              have hfu : f u = false := by
                rcases hrem with ⟨v, hv, _⟩ | ⟨v, hv, hfv⟩
                · rw [hrp0, Nat.zero_testBit] at hv; simp at hv
                · rw [hrn, Nat.testBit_two_pow, decide_eq_true_eq] at hv
                  subst hv; exact hfv
              have hholds' : Holds f tMask (fMask ||| (1 <<< u)) := by
                refine ⟨hholds.1, ?_⟩
                intro w hw
                rw [shiftLeft_one_eq_two_pow, Nat.testBit_or, Nat.testBit_two_pow,
                    Bool.or_eq_true, decide_eq_true_eq] at hw
                rcases hw with hw | rfl
                · exact hholds.2 w hw
                · exact hfu
              exact rupCheckHints_sound hdb ids tMask _ hholds' hchk
            · simp at hchk
          · simp at hchk

/-! ## Shallow-Stack Blocked Execution -/

def unpackChunkRev : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | k + 1, b, acc => unpackChunkRev k (b >>> 20) ((b &&& 0xFFFFF) :: acc)

def unpackChunks : List Nat → List Nat
  | [] => []
  | c :: cs => (unpackChunkRev 64 c []).reverse ++ unpackChunks cs

def readMask : Nat → List Nat → Nat → Option (Nat × List Nat)
  | 0, ts, acc => some (acc, ts)
  | k + 1, t :: ts, acc => readMask k ts (acc ||| (1 <<< t))
  | _ + 1, [], _ => none

def readList : Nat → List Nat → List Nat → Option (List Nat × List Nat)
  | 0, ts, acc => some (acc.reverse, ts)
  | k + 1, t :: ts, acc => readList k ts (t :: acc)
  | _ + 1, [], _ => none

def deleteIds : Nat → List Nat → ClauseTrie → Option (ClauseTrie × List Nat)
  | 0, ts, db => some (db, ts)
  | k + 1, id :: ts, db => deleteIds k ts (trieSet 20 db id none)
  | _ + 1, [], _ => none

theorem deleteIds_sat {f : Nat → Bool} :
    ∀ (k : Nat) (ts ts' : List Nat) (db db' : ClauseTrie),
      TrieSat f db → deleteIds k ts db = some (db', ts') → TrieSat f db'
  | 0, _, _, _, _, hdb, h => by simp [deleteIds] at h; rcases h with ⟨rfl, _⟩; exact hdb
  | _ + 1, [], _, _, _, _, h => by simp [deleteIds] at h
  | k + 1, id :: ts, ts', db, db', hdb, h => by
    simp only [deleteIds] at h
    exact deleteIds_sat k ts ts' _ db' (trieSet_sat 20 db id none hdb trivial) h

inductive BlockResult where
  | failed
  | cont (db : ClauseTrie)
  | proved

/-- Execute one small block (at most 64 steps):
    * opcode `0`: end of intermediate block → `.cont db`
    * opcode `1`: add RUP clause (if empty clause `(0, 0)` passes → `.proved`)
    * opcode `2`: delete clauses -/
def runBlock : Nat → ClauseTrie → List Nat → BlockResult
  | 0, db, _ => .cont db
  | _ + 1, db, [] => .cont db
  | fuel + 1, db, op :: ts =>
    if op == 0 then
      .cont db
    else if op == 1 then
      match ts with
      | id :: nPos :: ts1 =>
        match readMask nPos ts1 0 with
        | some (pos, nNeg :: ts2) =>
          match readMask nNeg ts2 0 with
          | some (neg, nHints :: ts3) =>
            match readList nHints ts3 [] with
            | some (hints, ts4) =>
              if rupCheckHints db hints neg pos then
                if pos == 0 && neg == 0 then .proved
                else runBlock fuel (trieSet 20 db id (some (pos, neg))) ts4
              else .failed
            | none => .failed
          | _ => .failed
        | _ => .failed
      | _ => .failed
    else if op == 2 then
      match ts with
      | nDel :: ts1 =>
        match deleteIds nDel ts1 db with
        | some (db', ts2) => runBlock fuel db' ts2
        | none => .failed
      | _ => .failed
    else .failed

def BlockResult.Sound (f : Nat → Bool) : BlockResult → Prop
  | .failed => True
  | .cont db => TrieSat f db
  | .proved => False

theorem runBlock_sound {f : Nat → Bool} :
    ∀ (fuel : Nat) (db : ClauseTrie) (ts : List Nat),
      TrieSat f db → (runBlock fuel db ts).Sound f
  | 0, _, _, hdb => hdb
  | _ + 1, _, [], hdb => hdb
  | fuel + 1, db, op :: ts, hdb => by
    simp only [runBlock]
    split
    · exact hdb
    · split
      · cases ts with
        | nil => trivial
        | cons id ts0 =>
          cases ts0 with
          | nil => trivial
          | cons nPos ts1 =>
            simp only
            cases hm1 : readMask nPos ts1 0 with
            | none => trivial
            | some p1 =>
              rcases p1 with ⟨pos, ts1'⟩
              cases ts1' with
              | nil => trivial
              | cons nNeg ts2 =>
                simp only
                cases hm2 : readMask nNeg ts2 0 with
                | none => trivial
                | some p2 =>
                  rcases p2 with ⟨neg, ts2'⟩
                  cases ts2' with
                  | nil => trivial
                  | cons nHints ts3 =>
                    simp only
                    cases hl : readList nHints ts3 [] with
                    | none => trivial
                    | some p3 =>
                      rcases p3 with ⟨hints, ts4⟩
                      simp only
                      split
                      · next hrup =>
                        have hc : ClauseSat f (pos, neg) := by
                          apply Classical.byContradiction
                          intro hnc
                          exact rupCheckHints_sound hdb hints neg pos (holds_of_not_clauseSat hnc) hrup
                        split
                        · next hemp =>
                          rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hemp
                          rw [hemp.1, hemp.2] at hc
                          exact not_clauseSat_empty f hc
                        · exact runBlock_sound fuel _ ts4 (trieSet_sat 20 db id (some (pos, neg)) hdb hc)
                      · trivial
      · split
        · cases ts with
          | nil => trivial
          | cons nDel ts1 =>
            simp only
            cases hd : deleteIds nDel ts1 db with
            | none => trivial
            | some p =>
              rcases p with ⟨db', ts2⟩
              exact runBlock_sound fuel db' ts2 (deleteIds_sat nDel ts1 ts2 db db' hdb hd)
        · trivial

/-- Execute a list of small step-blocks sequentially (each block unpacks its own
    tiny list of 64-token chunks, keeping kernel recursion depth `< 500`). -/
def runBlocks : ClauseTrie → List (List Nat) → Bool
  | _, [] => false
  | db, blkChunks :: rest =>
    match runBlock 64 db (unpackChunks blkChunks) with
    | .proved => true
    | .cont db' => if forceTrie db' then runBlocks db' rest else false
    | .failed => false

theorem runBlocks_sound {f : Nat → Bool} :
    ∀ (blks : List (List Nat)) (db : ClauseTrie),
      TrieSat f db → runBlocks db blks = true → False
  | [], _, _, h => by simp [runBlocks] at h
  | blkChunks :: rest, db, hdb, h => by
    simp only [runBlocks] at h
    have hbs := runBlock_sound (f := f) 64 db (unpackChunks blkChunks) hdb
    cases hr : runBlock 64 db (unpackChunks blkChunks) with
    | proved => rw [hr] at hbs; exact hbs
    | cont db' =>
      rw [hr] at h hbs
      simp only at h
      split at h
      · exact runBlocks_sound rest db' hbs h
      · simp at h
    | failed => rw [hr] at h; simp at h

/-- Top-level shallow-stack kernel RUP checker with UNSAT-core filtering (`usedMask`). -/
def checkUnsatGroups (groups : List (List (Nat × Nat))) (usedMask : Nat) (blocks : List (List Nat)) : Bool :=
  match loadGroups usedMask groups 0 1 .leaf with
  | none => false
  | some db => if forceTrie db then runBlocks db blocks else false

/-- **Main Soundness Theorem**: if `checkUnsatGroups groups usedMask blocks = true`,
    then `groups` is unsatisfiable (`UnsatGroups groups`). -/
theorem checkUnsatGroups_sound (groups : List (List (Nat × Nat))) (usedMask : Nat) (blocks : List (List Nat))
    (h : checkUnsatGroups groups usedMask blocks = true) : UnsatGroups groups := by
  intro f hsat
  unfold checkUnsatGroups at h
  cases hl : loadGroups usedMask groups 0 1 .leaf with
  | none => simp [hl] at h
  | some db =>
    simp only [hl] at h
    split at h
    · have hdb : TrieSat f db := loadGroups_sat usedMask groups 0 1 .leaf db hsat trivial hl
      exact runBlocks_sound blocks db hdb h
    · simp at h

end KernelRUP
