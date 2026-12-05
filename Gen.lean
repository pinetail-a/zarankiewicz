import ZarankiewiczStep1.Basic
import ZarankiewiczStep1.BookRamseySAT

/-!
  # `z-gen` — generate DIMACS CNF files from verified Lean encodings

  Subcommands:
  * `z-gen <m> <n> <s> <t> <k> <out.cnf>` (Zarankiewicz upper bound)
  * `z-gen book <m> <n> <N> <plen> <out.cnf>` (Symmetry-broken Book Ramsey upper bound)
-/

open Std.Sat

def maskToDimacsLits (numVars mask : Nat) (sign : Int) : List String :=
  ((List.range numVars).filter (fun v => mask.testBit v)).map fun v =>
    toString (sign * Int.ofNat (v + 1))

def bitmaskClausesToDimacs (numVars : Nat) (cls : List (Nat × Nat)) : String :=
  let header := s!"p cnf {numVars} {cls.length}\n"
  let lines := cls.map fun (pos, neg) =>
    let lits := maskToDimacsLits numVars pos 1 ++ maskToDimacsLits numVars neg (-1)
    String.intercalate " " (lits ++ ["0"]) ++ "\n"
  header ++ String.join lines

def main (args : List String) : IO UInt32 := do
  match args with
  | ["book", mStr, nStr, nVertStr, plenStr, outFile] =>
    match mStr.toNat?, nStr.toNat?, nVertStr.toNat?, plenStr.toNat? with
    | some m, some n, some N, some plen =>
      let cls := (BookRamseySAT.encodeBookRamseyGroups m n N plen).flatten
      IO.FS.writeFile outFile (bitmaskClausesToDimacs (N * N) cls)
      IO.println s!"z-gen: wrote R(B_{m}, B_{n}) ≤ {N} (plen={plen}) CNF ({cls.length} clauses) to {outFile}"
      return 0
    | _, _, _, _ =>
      IO.eprintln "z-gen: book arguments m n N plen must be natural numbers"
      return 1
  | [mStr, nStr, sStr, tStr, kStr, outFile] =>
    match mStr.toNat?, nStr.toNat?, sStr.toNat?, tStr.toNat?, kStr.toNat? with
    | some m, some n, some s, some t, some k =>
      let cnf := ZarankiewiczStep1.encodeZarankiewiczUpper m n s t k
      unless LRATCatcher.dimacsRoundTrip cnf do
        IO.eprintln "z-gen: round-trip self-check failed"
        return 1
      IO.FS.writeFile outFile cnf.dimacs
      IO.println s!"z-gen: wrote Z({m}, {n}, {s}, {t}) ≤ {k} CNF ({cnf.clauses.size} clauses) to {outFile}"
      return 0
    | _, _, _, _, _ =>
      IO.eprintln "z-gen: arguments m n s t k must be natural numbers"
      return 1
  | _ =>
    IO.eprintln "usage: z-gen <m> <n> <s> <t> <k> <out.cnf> | z-gen book <m> <n> <N> <plen> <out.cnf>"
    return 1
