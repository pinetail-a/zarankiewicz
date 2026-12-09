#!/usr/bin/env python3
"""
Step 1: Construct diagonally symmetric (A = A^T) K_{3,3}-free witnesses via
Hankel/back-circulant transformation of circulant matrices and principal submatrix
deletions, and test whether Davies' extremal square witnesses (n=17..24) can be
symmetrized by row/column permutations.
"""
import itertools
import urllib.request
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAPS_CERTS = REPO_ROOT.parent / "leaps-in-bounds" / "certificates" / "zarankiewicz"
OUT_DIR = REPO_ROOT / "examples" / "zarankiewicz_witnesses"


def load_yml_matrix(path: Path) -> list[list[int]]:
    lines = []
    in_data = False
    with open(path, encoding="utf-8") as f:
        for raw in f:
            s = raw.strip()
            if s == "data: |":
                in_data = True
                continue
            if in_data:
                if s and all(ch in "01" for ch in s):
                    lines.append(s)
                elif s:
                    break
    return [[int(ch) for ch in ln] for ln in lines]


def is_k33_free(mat: list[list[int]]) -> bool:
    m = len(mat)
    masks = []
    for r in mat:
        mask = 0
        for c, v in enumerate(r):
            if v:
                mask |= 1 << c
        masks.append(mask)
    for i, j, k in itertools.combinations(range(m), 3):
        if (masks[i] & masks[j] & masks[k]).bit_count() >= 3:
            return False
    return True


def is_symmetric(mat: list[list[int]]) -> bool:
    n = len(mat)
    return all(len(r) == n for r in mat) and all(
        mat[i][j] == mat[j][i] for i in range(n) for j in range(i + 1, n)
    )


def save_matrix(mat: list[list[int]], path: Path) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        for r in mat:
            f.write("".join(str(x) for x in r) + "\n")


def delete_principal(mat: list[list[int]], drop: set[int]) -> list[list[int]]:
    n = len(mat)
    keep = [i for i in range(n) if i not in drop]
    return [[mat[i][j] for j in keep] for i in keep]


def hankel_from_circulant_row0(n: int, row0: list[int]) -> list[list[int]]:
    """
    If row i of circulant C has C[i, j] = 1 iff (j - i) mod n in S,
    then reversing column order (or using H[i, j] = 1 iff (i + j) mod n in S)
    gives a diagonally symmetric matrix H = H^T obtained from C by row reversal
    (since (n - 1 - i) -> i maps j - i to j + i - (n - 1)), preserving K_{s,t}-freeness.
    More directly: H[i][j] = C[(-i) % n][j] = row0[(i + j) % n].
    """
    S = {idx for idx, val in enumerate(row0) if val == 1}
    return [[1 if (i + j) % n in S else 0 for j in range(n)] for i in range(n)]


def check_symmetrizable_z3(mat: list[list[int]]) -> tuple[bool, str]:
    """
    Check if there exists a column permutation alpha such that M[i][alpha[j]] == M[j][alpha[i]]
    for all i, j (which is equivalent to M being row/col-permutation equivalent to a symmetric matrix).
    """
    import z3
    n = len(mat)
    row_degs = sorted(sum(r) for r in mat)
    col_degs = sorted(sum(mat[i][j] for i in range(n)) for j in range(n))
    if row_degs != col_degs:
        return False, f"degree distributions differ: rows={row_degs} vs cols={col_degs}"

    # Group columns by degree and rows by degree to prune search
    # If alpha(j) = c, then col_deg(c) == row_deg(j)
    solver = z3.Solver()
    alpha = [z3.Int(f"a_{j}") for j in range(n)]
    solver.add(z3.Distinct(alpha))
    for j in range(n):
        rdeg = sum(mat[j])
        valid_cols = [c for c in range(n) if sum(mat[i][c] for i in range(n)) == rdeg]
        solver.add(z3.Or([alpha[j] == c for c in valid_cols]))

    # M[i][alpha[j]] == M[j][alpha[i]]
    # Encode lookup M[i][alpha[j]] via Select or explicit Or over valid_cols
    for i in range(n):
        for j in range(i + 1, n):
            # Build boolean expressions for M[i][alpha[j]] == 1 and M[j][alpha[i]] == 1
            lhs = z3.Or([alpha[j] == c for c in range(n) if mat[i][c] == 1])
            rhs = z3.Or([alpha[i] == c for c in range(n) if mat[j][c] == 1])
            solver.add(lhs == rhs)

    res = solver.check()
    if res == z3.sat:
        m = solver.model()
        perm = [m.evaluate(alpha[j]).as_long() for j in range(n)]
        return True, f"symmetrizable (perm={perm})"
    elif res == z3.unsat:
        return False, "NOT symmetrizable (proved UNSAT by Z3 even though row/col degree multisets match)"
    else:
        return False, f"Z3 returned {res}"


def main():
    # 1. Symmetrize 28x28 circulant (weight 308)
    c28 = load_yml_matrix(LEAPS_CERTS / "zarankiewicz-28-3-lower-308.yml")
    S28 = sorted(idx for idx, v in enumerate(c28[0]) if v == 1)
    print(f"28x28 circulant S = {S28}, weight = {sum(sum(r) for r in c28)}")
    h28 = hankel_from_circulant_row0(28, c28[0])
    assert is_symmetric(h28) and is_k33_free(h28) and sum(sum(r) for r in h28) == 308
    save_matrix(h28, OUT_DIR / "z_28_28_3_3_sym_308.txt")
    print("Saved z_28_28_3_3_sym_308.txt (weight 308, symmetric, K33-free)")

    # Verify principal submatrix deletions on h28
    # Find best 1-, 2-, 3-index principal deletions
    for k, name_prefix in [(1, "z_27_27_3_3_sym"), (2, "z_26_26_3_3_sym"), (3, "z_25_25_3_3_sym")]:
        best_w = -1
        best_drop = None
        best_mat = None
        for drop in itertools.combinations(range(28), k):
            sub = delete_principal(h28, set(drop))
            w = sum(sum(r) for r in sub)
            if w > best_w:
                best_w = w
                best_drop = drop
                best_mat = sub
        assert is_symmetric(best_mat) and is_k33_free(best_mat)
        out_path = OUT_DIR / f"{name_prefix}_{best_w}.txt"
        save_matrix(best_mat, out_path)
        print(f"Best {28-k}x{28-k} symmetric principal deletion: drop={best_drop}, weight={best_w} -> {out_path.name}")

    # Also check specific plan deletions I={0}, I={0,1}, I={0,1,4}
    for drop, expected_w in [((0,), 287), ((0, 1), 268), ((0, 1, 4), 250)]:
        sub = delete_principal(h28, set(drop))
        w = sum(sum(r) for r in sub)
        print(f"  Check drop={drop}: weight={w} (expected {expected_w})")

    # Also symmetrize 30x30 circulant (weight 330)
    c30 = load_yml_matrix(LEAPS_CERTS / "zarankiewicz-30-3-lower-330.yml")
    h30 = hankel_from_circulant_row0(30, c30[0])
    assert is_symmetric(h30) and is_k33_free(h30) and sum(sum(r) for r in h30) == 330
    save_matrix(h30, OUT_DIR / "z_30_30_3_3_sym_330.txt")
    print("Saved z_30_30_3_3_sym_330.txt (weight 330, symmetric, K33-free)")

    # 2. Check Davies' extremal square witnesses n=17..24 for symmetrizability
    print("\n=== Symmetrizability of Davies extremal square witnesses (n=17..24) ===")
    davies_files = [
        (17, "z17-k33/witness-138.txt"),
        (17, "z17-k33/witness-138-six.txt"),
        (18, "z18-k33/witness-150.txt"),
        (19, "z19-k33/witness-164.txt"),
        (20, "z20-k33/witness-180.txt"),
        (21, "z21-k33/witness-193.txt"),
        (22, "z22-k33/witness-210.txt"),
        (23, "z23-k33/witness-225.txt"),
        (24, "z24-k33/witness-240.txt"),
    ]
    base_url = "https://raw.githubusercontent.com/jasondavies/zarankiewicz-numbers/021ba59ef03eeaecfe8d1bc338ae0bdbd7e594d6/"
    for n, rel in davies_files:
        url = base_url + rel
        txt = urllib.request.urlopen(url, timeout=15).read().decode("utf-8")
        mat = [[int(ch) for ch in ln.strip()] for ln in txt.splitlines() if ln.strip()]
        w = sum(sum(r) for r in mat)
        ok, msg = check_symmetrizable_z3(mat)
        print(f"  n={n:2d} ({rel}, w={w}): {msg}")


if __name__ == "__main__":
    main()
