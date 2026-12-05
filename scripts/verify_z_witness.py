#!/usr/bin/env python3
"""
Independent, dependency-free exhaustive verifier for Zarankiewicz 0-1 matrices.
Verifies that an m x n binary matrix has exactly `ones` 1-entries and contains
ZERO s x t all-ones submatrices by checking every C(m, s) row combination.
"""
import itertools
import sys


def verify_matrix_file(path: str, m: int, n: int, s: int, t: int):
    rows = []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            if len(line) != n or any(ch not in "01" for ch in line):
                raise ValueError(f"Invalid row '{line}' (expected length {n} of 0/1)")
            mask = 0
            for c, ch in enumerate(line):
                if ch == "1":
                    mask |= 1 << c
            rows.append(mask)
    if len(rows) != m:
        raise ValueError(f"Expected {m} rows, got {len(rows)}")
    ones = sum(r.bit_count() for r in rows)
    for comb in itertools.combinations(rows, s):
        inter = comb[0]
        for r in comb[1:]:
            inter &= r
        if inter.bit_count() >= t:
            raise ValueError(f"Found K_{{{s},{t}}} violation (intersection size {inter.bit_count()})")
    return ones


if __name__ == "__main__":
    if len(sys.argv) != 6:
        print("usage: verify_z_witness.py <matrix.txt> <m> <n> <s> <t>", file=sys.stderr)
        sys.exit(1)
    path = sys.argv[1]
    m, n, s, t = map(int, sys.argv[2:6])
    ones = verify_matrix_file(path, m, n, s, t)
    print(f"VERIFIED: {path} is a valid {m}x{n} K_{{{s},{t}}}-free matrix with {ones} ones.")
