import ZarankiewiczStep1.Basic

/-!
  # `z-gen` — generate DIMACS CNF files from the verified Zarankiewicz encoding
-/

open Std.Sat

def main (args : List String) : IO UInt32 := do
  match args with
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
    IO.eprintln "usage: z-gen <m> <n> <s> <t> <k> <out.cnf>"
    return 1
