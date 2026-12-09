#!/usr/bin/env python3
"""Extract and verify exact integer Farkas certificates for Zarankiewicz upper bounds
via Davies-Gill-Horsley (DGH) Theorem 1.2 + LP / Branch-and-Bound ILP.
"""
from __future__ import annotations

import math
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Tuple
import z3


def nat_choose(n: int, k: int) -> int:
    if n < 0 or k < 0 or k > n:
        return 0
    return math.comb(n, k)


def dgh_params(m: int, t: int, v: int, s: int, k: int) -> Tuple[int, int, int, int]:
    assert 1 <= t <= s <= k <= m
    assert 1 <= v < s
    D = nat_choose(k - v, s - v)
    assert D >= 1
    R = (t - 1) * nat_choose(m - v, s - v)
    c_dgh = R // D
    alpha = R % D
    return D, R, c_dgh, alpha


def base_coeff(s: int, d: int) -> int:
    return nat_choose(d, s)


def base_rhs(m: int, t: int, s: int) -> int:
    return (t - 1) * nat_choose(m, s)


def dgh_coeff(m: int, t: int, v: int, s: int, k: int, d: int) -> int:
    D, _, _, alpha = dgh_params(m, t, v, s, k)
    sub = d - v if d >= v else 0
    if d < k:
        return (nat_choose(sub, s - v) - alpha) * nat_choose(d, v)
    else:
        return (D - alpha) * nat_choose(d, v)


def dgh_rhs(m: int, t: int, v: int, s: int, k: int) -> int:
    D, _, c_dgh, alpha = dgh_params(m, t, v, s, k)
    return nat_choose(m, v) * (D - alpha) * c_dgh


def z3_fraction(val) -> Fraction:
    return Fraction(val.numerator_as_long(), val.denominator_as_long())


def build_rows(
    m: int,
    t: int,
    base_ss: Sequence[int],
    dgh_tuples: Sequence[Tuple[int, int, int]],
    branch_cons: Sequence[Tuple[List[int], int]],
) -> Tuple[List[List[int]], List[int]]:
    rows_A: List[List[int]] = []
    rows_R: List[int] = []
    for s_b in base_ss:
        assert t <= s_b <= m
        rows_A.append([base_coeff(s_b, d) for d in range(m + 1)])
        rows_R.append(base_rhs(m, t, s_b))
    for (v, s, k) in dgh_tuples:
        rows_A.append([dgh_coeff(m, t, v, s, k, d) for d in range(m + 1)])
        rows_R.append(dgh_rhs(m, t, v, s, k))
    for (a_vec, rhs) in branch_cons:
        assert len(a_vec) == m + 1
        rows_A.append(list(a_vec))
        rows_R.append(rhs)
    return rows_A, rows_R


def solve_farkas_real_then_int(
    m: int,
    n: int,
    t: int,
    U: int,
    base_ss: Sequence[int],
    dgh_tuples: Sequence[Tuple[int, int, int]],
    branch_cons: Sequence[Tuple[List[int], int]],  # (a_d list of len m+1, rhs)
) -> Optional[Tuple[int, int, List[int]]]:
    """Find integers lam_deg >= 1, lam_n, mu_i >= 0 such that:
    - for all d in 0..m: lam_deg * d + lam_n <= sum_i mu_i * A[i][d]
    - sum_i mu_i * RHS[i] < lam_deg * U + lam_n * n
    First checks LP feasibility in Reals (minimal slack), then finds small Integers.
    """
    rows_A, rows_R = build_rows(m, t, base_ss, dgh_tuples, branch_cons)

    r = len(rows_A)
    # Step 1: check exact LP dual feasibility in Reals (fast simplex!)
    lam_n_r = z3.Real("lam_n")
    mu_r = [z3.Real(f"mu_{i}") for i in range(r)]
    s_real = z3.Solver()
    for i in range(r):
        s_real.add(mu_r[i] >= 0)
    for d in range(m + 1):
        s_real.add(z3.RealVal(d) + lam_n_r <= z3.Sum([mu_r[i] * rows_A[i][d] for i in range(r)]))
    s_real.add(z3.Sum([mu_r[i] * rows_R[i] for i in range(r)]) < z3.RealVal(U) + lam_n_r * n)
    if s_real.check() != z3.sat:
        return None

    # Now try maximizing gap subject to bound or minimizing sum(mu) with integer solution if fast (500ms timeout)
    opt = z3.Optimize()
    opt.set("timeout", 400)
    lam_deg = z3.Int("lam_deg")
    lam_n = z3.Int("lam_n")
    mu = [z3.Int(f"mu_i_{i}") for i in range(r)]
    opt.add(lam_deg >= 1)
    for i in range(r):
        opt.add(mu[i] >= 0)
    for d in range(m + 1):
        opt.add(lam_deg * d + lam_n <= z3.Sum([mu[i] * rows_A[i][d] for i in range(r)]))
    opt.add(z3.Sum([mu[i] * rows_R[i] for i in range(r)]) <= lam_deg * U + lam_n * n - 1)
    opt.minimize(lam_deg + z3.Sum(mu))
    if opt.check() == z3.sat:
        mdl = opt.model()
        ld = mdl[lam_deg].as_long()
        ln = mdl[lam_n].as_long()
        ms = [mdl[mu[i]].as_long() for i in range(r)]
        g = math.gcd(ld, abs(ln), *ms)
        ld, ln, ms = ld // g, ln // g, [v // g for v in ms]
        verify_farkas(m, n, U, rows_A, rows_R, ld, ln, ms)
        return ld, ln, ms

    # Fast Real LP fallback: minimize sum(mu) with strict rational slack, or use s_real model
    mdl_r = s_real.model()
    frac_ln = z3_fraction(mdl_r.evaluate(lam_n_r, model_completion=True))
    frac_ms = [z3_fraction(mdl_r.evaluate(mu_r[i], model_completion=True)) for i in range(r)]
    lcm_den = math.lcm(frac_ln.denominator, *[f.denominator for f in frac_ms])
    ld = lcm_den
    ln = int(frac_ln * lcm_den)
    ms = [int(f * lcm_den) for f in frac_ms]
    g = math.gcd(ld, abs(ln), *ms)
    ld, ln, ms = ld // g, ln // g, [v // g for v in ms]
    verify_farkas(m, n, U, rows_A, rows_R, ld, ln, ms)
    return ld, ln, ms


def verify_farkas(
    m: int,
    n: int,
    U: int,
    rows_A: Sequence[Sequence[int]],
    rows_R: Sequence[int],
    lam_deg: int,
    lam_n: int,
    mu: Sequence[int],
) -> None:
    assert lam_deg >= 1
    assert len(mu) == len(rows_A) == len(rows_R)
    for m_i in mu:
        assert m_i >= 0
    for d in range(m + 1):
        lhs = lam_deg * d + lam_n
        rhs = sum(mu[i] * rows_A[i][d] for i in range(len(mu)))
        assert lhs <= rhs, f"d={d}: {lhs} > {rhs}"
    rhs_total = sum(mu[i] * rows_R[i] for i in range(len(mu)))
    lhs_total = lam_deg * U + lam_n * n
    assert rhs_total < lhs_total, (
        f"rhs_total={rhs_total} >= lhs_total={lhs_total} "
        f"(lam_deg={lam_deg}, lam_n={lam_n}, mu={mu}, R={rows_R})"
    )


def check_ilp_feasible(
    m: int, n: int, t: int, U: int,
    base_ss: Sequence[int],
    dgh_tuples: Sequence[Tuple[int, int, int]],
    branch_cons: Sequence[Tuple[List[int], int]],
) -> Optional[List[int]]:
    rows_A, rows_R = build_rows(m, t, base_ss, dgh_tuples, branch_cons)
    s = z3.Solver()
    x = [z3.Int(f"x_{d}") for d in range(m + 1)]
    for d in range(m + 1):
        s.add(x[d] >= 0)
    s.add(z3.Sum(x) == n)
    s.add(z3.Sum([d * x[d] for d in range(m + 1)]) >= U)
    for cs, rhs in zip(rows_A, rows_R):
        s.add(z3.Sum([cs[d] * x[d] for d in range(m + 1)]) <= rhs)
    if s.check() == z3.sat:
        mdl = s.model()
        return [mdl[x[d]].as_long() for d in range(m + 1)]
    return None


def find_lp_max(
    m: int, n: int, t: int,
    base_ss: Sequence[int],
    dgh_tuples: Sequence[Tuple[int, int, int]],
    branch_cons: Sequence[Tuple[List[int], int]],
) -> Optional[Tuple[Fraction, List[Fraction]]]:
    rows_A, rows_R = build_rows(m, t, base_ss, dgh_tuples, branch_cons)
    opt = z3.Optimize()
    x = [z3.Real(f"xr_{d}") for d in range(m + 1)]
    for d in range(m + 1):
        opt.add(x[d] >= 0)
    opt.add(z3.Sum(x) == n)
    for cs, rhs in zip(rows_A, rows_R):
        opt.add(z3.Sum([cs[d] * x[d] for d in range(m + 1)]) <= rhs)
    obj = z3.Sum([d * x[d] for d in range(m + 1)])
    opt.maximize(obj)
    if opt.check() != z3.sat:
        return None
    mdl = opt.model()
    vals = [z3_fraction(mdl.evaluate(x[d], model_completion=True)) for d in range(m + 1)]
    obj_val = sum(d * vals[d] for d in range(m + 1))
    return obj_val, vals


def single_var_vec(m: int, d: int, sign: int) -> List[int]:
    v = [0] * (m + 1)
    v[d] = sign
    return v


def tail_vec(m: int, d_lo: int, sign: int) -> List[int]:
    return [sign if d >= d_lo else 0 for d in range(m + 1)]


def iter_row_del(m_start: int, n_target: int, val: int) -> int:
    m = m_start
    cur = val
    while m < n_target:
        cur = ((m + 1) * cur) // m
        m += 1
    return cur


def search_bb_tree(
    m: int, n: int, t: int, U: int,
    base_ss: Sequence[int],
    dgh_tuples: Sequence[Tuple[int, int, int]],
    branch_cons: List[Tuple[str, List[int], int]],
    depth_left: int,
):
    """Return nested tree dict or None if depth_left insufficient."""
    cons_only = [(a, r) for (_, a, r) in branch_cons]
    cert = solve_farkas_real_then_int(m, n, t, U, base_ss, dgh_tuples, cons_only)
    if cert is not None:
        return {"type": "leaf", "cons": [lbl for (lbl, _, _) in branch_cons], "cert": cert}
    if depth_left == 0:
        return None
    lp = find_lp_max(m, n, t, base_ss, dgh_tuples, cons_only)
    if lp is None:
        raise RuntimeError("LP empty unexpectedly")
    obj_val, vals = lp
    candidates = []
    for d in range(m + 1):
        if vals[d].denominator != 1:
            fl = math.floor(vals[d])
            candidates.append((f"x_{d}", single_var_vec(m, d, 1), fl))
    for d_lo in range(1, m + 1):
        s_val = sum(vals[d] for d in range(d_lo, m + 1))
        if s_val.denominator != 1:
            fl = math.floor(s_val)
            candidates.append((f"tail_{d_lo}", tail_vec(m, d_lo, 1), fl))
    candidates.sort(key=lambda c: (0 if c[0].startswith("x_") else 1))

    scored = []
    for name, vec_pos, fl in candidates:
        vec_neg = [-v for v in vec_pos]
        c_le = cons_only + [(vec_pos, fl)]
        c_ge = cons_only + [(vec_neg, -(fl + 1))]
        lp_le = find_lp_max(m, n, t, base_ss, dgh_tuples, c_le)
        lp_ge = find_lp_max(m, n, t, base_ss, dgh_tuples, c_ge)
        s_le = float(lp_le[0]) if lp_le else -1.0
        s_ge = float(lp_ge[0]) if lp_ge else -1.0
        scored.append((max(s_le, s_ge), name, vec_pos, vec_neg, fl))
    scored.sort(key=lambda z: z[0])

    for _, name, vec_pos, vec_neg, fl in scored[:8]:
        left = search_bb_tree(
            m, n, t, U, base_ss, dgh_tuples,
            branch_cons + [(f"{name} <= {fl}", vec_pos, fl)],
            depth_left - 1,
        )
        if left is None:
            continue
        right = search_bb_tree(
            m, n, t, U, base_ss, dgh_tuples,
            branch_cons + [(f"{name} >= {fl + 1}", vec_neg, -(fl + 1))],
            depth_left - 1,
        )
        if right is None:
            continue
        return {
            "type": "branch",
            "name": name,
            "bound": fl,
            "left": left,
            "right": right,
        }
    return None


def count_leaves(tree) -> int:
    if tree["type"] == "leaf":
        return 1
    return count_leaves(tree["left"]) + count_leaves(tree["right"])


def print_tree(tree, indent: int = 0) -> None:
    pad = "  " * indent
    if tree["type"] == "leaf":
        ld, ln, ms = tree["cert"]
        print(f"{pad}LEAF {tree['cons']} -> lam_deg={ld}, lam_n={ln}, mu={ms}")
    else:
        print(f"{pad}BRANCH {tree['name']} <= {tree['bound']} | >= {tree['bound'] + 1}")
        print_tree(tree["left"], indent + 1)
        print_tree(tree["right"], indent + 1)


def generate_dgh_tuples(m: int, t: int, ks: Sequence[int]) -> List[Tuple[int, int, int]]:
    res = []
    for k in ks:
        for v in range(1, t):
            s = t
            if s <= k <= m:
                res.append((v, s, k))
    return res


def main() -> None:
    # All 8 clean/1-split targets first
    targets = [
        ("z(34;2) <= 211", 34, 34, 2, 212, [2], [(1, 2, 6)], []),
        ("z(36;2) <= 230 via (35,36)<=224", 35, 36, 2, 225, [2], [(1, 2, 6)], []),
        ("z(26;3) <= 301 via (16,26)<=191", 16, 26, 3, 192, [3], [(2, 3, 7)], []),
        ("z(30;3) <= 380 via (28,30)<=356", 28, 30, 3, 357, [3], generate_dgh_tuples(28, 3, [11, 12]), []),
        ("z(9;2) <= 29 via (8,9)<=26", 8, 9, 2, 27, [2], [(1, 2, 3)], []),
        ("z(8;3) <= 42 via (7,8)<=37", 7, 8, 3, 38, [3], [(2, 3, 5)], []),
    ]

    for label, m, n, t, U, base_ss, tuples, bcons in targets:
        cert = solve_farkas_real_then_int(m, n, t, U, base_ss, tuples, bcons)
        assert cert is not None, f"Failed for {label}"
        ld, ln, ms = cert
        names = [f"base({sb})" for sb in base_ss] + [f"dgh{tup}" for tup in tuples]
        nz = [(nm, mu_v) for nm, mu_v in zip(names, ms) if mu_v != 0]
        print(f"=== {label} ===")
        print(f"  m={m}, n={n}, t={t}, U={U} (proves <= {U-1})")
        print(f"  lam_deg={ld}, lam_n={ln}, active={nz}")

    # z(25;3) <= 282: 1-split
    print("=== z(25;3) <= 282 (1-split) ===")
    t25 = generate_dgh_tuples(25, 3, [12, 13])
    tree25 = search_bb_tree(25, 25, 3, 283, [3], t25, [], depth_left=1)
    assert tree25 is not None
    print(f"  leaves={count_leaves(tree25)}, base=[3], DGH={t25}")
    print_tree(tree25, 1)

    # z(29;3) <= 360 via (28,29) <= 348: 1-split
    print("=== z(29;3) <= 360 via (28,29)<=348 (1-split) ===")
    t29 = generate_dgh_tuples(28, 3, [11, 12, 13])
    tree29 = search_bb_tree(28, 29, 3, 349, [3], t29, [], depth_left=1)
    assert tree29 is not None
    print(f"  leaves={count_leaves(tree29)}, base=[3], DGH={t29}")
    print_tree(tree29, 1)
    assert iter_row_del(28, 29, 348) == 360

    # z(28;3) <= 340: depth-2 or depth-3 search
    print("=== z(28;3) <= 340 ===")
    t28 = generate_dgh_tuples(28, 3, [11, 12])
    assert check_ilp_feasible(28, 28, 3, 341, [3], t28, []) is None, "ILP should be UNSAT!"
    tree28 = None
    for depth in [1, 2, 3, 4]:
        tree28 = search_bb_tree(28, 28, 3, 341, [3], t28, [], depth_left=depth)
        if tree28 is not None:
            print(f"  Found at depth <= {depth}, leaves={count_leaves(tree28)}, base=[3], DGH={t28}")
            break
    if tree28 is not None:
        print_tree(tree28, 1)
    else:
        print("  WARNING: no tree found up to depth 4!")


if __name__ == "__main__":
    main()
