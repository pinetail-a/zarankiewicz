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


def is_symmetric_file(path: str) -> bool:
    rows = []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if line:
                rows.append(line)
    n = len(rows)
    if any(len(r) != n for r in rows):
        return False
    return all(rows[i][j] == rows[j][i] for i in range(n) for j in range(i + 1, n))


if __name__ == "__main__":
    args = sys.argv[1:]
    check_sym = False
    if "--symmetric" in args:
        check_sym = True
        args = [a for a in args if a != "--symmetric"]
    if len(args) != 5:
        print("usage: verify_z_witness.py [--symmetric] <matrix.txt> <m> <n> <s> <t>", file=sys.stderr)
        sys.exit(1)
    path = args[0]
    m, n, s, t = map(int, args[1:5])
    ones = verify_matrix_file(path, m, n, s, t)
    if check_sym:
        if m != n or not is_symmetric_file(path):
            raise ValueError(f"{path} is NOT diagonally symmetric (A != A^T)")
        print(f"VERIFIED: {path} is a valid SYMMETRIC {m}x{n} K_{{{s},{t}}}-free matrix with {ones} ones.")
    else:
        print(f"VERIFIED: {path} is a valid {m}x{n} K_{{{s},{t}}}-free matrix with {ones} ones.")
