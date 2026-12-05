#!/usr/bin/env python3
"""
Solve a sparse-variable DIMACS CNF with CaDiCaL by bijectively compacting active
variable IDs to `1..K` (so CaDiCaL's decision queue sees only active variables in
row-major order), then translating literal IDs in the ASCII LRAT proof back to the
original variable IDs while preserving all clause IDs `1..M` unchanged.
"""
import os
import subprocess
import sys
import tempfile


def solve_with_compact_vars(cadical_bin: str, cnf_path: str, lrat_out_path: str):
    clauses = []
    used_vars = set()
    with open(cnf_path) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("c") or line.startswith("p"):
                continue
            cl = []
            for tok in line.split():
                lit = int(tok)
                if lit != 0:
                    cl.append(lit)
                    used_vars.add(abs(lit))
            clauses.append(cl)

    sorted_vars = sorted(used_vars)
    fwd = {v: i + 1 for i, v in enumerate(sorted_vars)}
    inv = {i + 1: v for i, v in enumerate(sorted_vars)}

    with tempfile.TemporaryDirectory() as tmp:
        comp_cnf = os.path.join(tmp, "compact.cnf")
        comp_lrat = os.path.join(tmp, "compact.lrat")
        with open(comp_cnf, "w") as out:
            out.write(f"p cnf {len(sorted_vars)} {len(clauses)}\n")
            for cl in clauses:
                mapped = [fwd[abs(l)] if l > 0 else -fwd[abs(l)] for l in cl]
                out.write(" ".join(map(str, mapped)) + " 0\n")

        res = subprocess.run(
            [cadical_bin, "--lrat", "--no-binary", "--no-factor", comp_cnf, comp_lrat],
            capture_output=True,
            text=True,
        )
        if res.returncode != 20:
            sys.stderr.write(res.stdout + res.stderr)
            raise RuntimeError(f"Expected UNSAT (exit 20), got {res.returncode}")

        with open(comp_lrat) as inp, open(lrat_out_path, "w") as out:
            for raw in inp:
                parts = raw.strip().split()
                if not parts or parts[0].startswith("c"):
                    continue
                if len(parts) >= 2 and parts[1] == "d":
                    out.write(raw)
                else:
                    nums = [int(x) for x in parts]
                    cid = nums[0]
                    z1 = nums.index(0, 1)
                    lits = nums[1:z1]
                    rest = nums[z1:]  # starts with 0, followed by clause ID hints and 0
                    orig_lits = [inv[abs(l)] if l > 0 else -inv[abs(l)] for l in lits]
                    out.write(" ".join(map(str, [cid] + orig_lits + rest)) + "\n")


if __name__ == "__main__":
    if len(sys.argv) != 4:
        print("usage: solve_compact.py <cadical_bin> <in.cnf> <out.lrat>", file=sys.stderr)
        sys.exit(1)
    solve_with_compact_vars(sys.argv[1], sys.argv[2], sys.argv[3])
