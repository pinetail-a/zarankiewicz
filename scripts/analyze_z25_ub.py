#!/usr/bin/env python3
"""
Step 3 Analysis:
1. Exact deletion upper-bound ladder from z(24,24;3,3) = 240 and the new theorem
   z(24,25;3,3) <= 249 (proved by scripts/prove_z24x25_ub.cpp), compared against
   Roman (1975) bounds and 2026-12-08 literature/leaps-in-bounds records.
2. Structural & Z3 integer-LP analysis of 25x25 at weight 259 (general & symmetric)
   and 24x25 at weight 249.
"""
import math
from fractions import Fraction
import z3


def roman_bound_one_way(m: int, n: int, s: int, t: int) -> int:
    R = (t - 1) * math.comb(m, s)
    if n * math.comb(m, s) <= R:
        return m * n
    best = m * n
    for k in range(s - 1, m + 1):
        val = Fraction(R, math.comb(k, s - 1)) + Fraction((k + 1) * (s - 1) * n, s)
        best = min(best, int(val))
    return best


def roman_bound(m: int, n: int, s: int, t: int) -> int:
    return min(roman_bound_one_way(m, n, s, t), roman_bound_one_way(n, m, t, s))


def deletion_ladder(start_24_24: int, start_24_25: int, max_n: int = 30):
    ub = {(24, 24): start_24_24, (24, 25): start_24_25}
    for n in range(25, max_n + 1):
        # Square n x n from (n-1) x n
        ub[(n, n)] = min(roman_bound(n, n, 3, 3), (n * ub[(n - 1, n)]) // (n - 1))
        if n < max_n:
            # Rectangle n x (n+1) from n x n
            ub[(n, n + 1)] = min(roman_bound(n, n + 1, 3, 3), ((n + 1) * ub[(n, n)]) // n)
    return ub


def max_load_triple_packing(p: int, num_blocks: int, max_block_sz: int, min_pt_load: int, max_n5: int | None = None) -> int:
    """
    Use Z3 Optimize to find maximum total load sum_{k=0..max_block_sz} k * x_k
    subject to:
      sum x_k = num_blocks
      sum C(k, 3) * x_k <= C(p, 3)
      sum k * x_k >= p * min_pt_load
      optional: x_5 <= max_n5
    """
    opt = z3.Optimize()
    x = [z3.Int(f"x_{k}") for k in range(max_block_sz + 1)]
    for v in x:
        opt.add(v >= 0)
    opt.add(sum(x) == num_blocks)
    opt.add(sum(math.comb(k, 3) * x[k] for k in range(3, max_block_sz + 1)) <= math.comb(p, 3))
    if max_n5 is not None and max_block_sz >= 5:
        opt.add(x[5] <= max_n5)
    tot = sum(k * x[k] for k in range(1, max_block_sz + 1))
    opt.add(tot >= p * min_pt_load)
    opt.maximize(tot)
    if opt.check() != z3.sat:
        return -1
    m = opt.model()
    return m.evaluate(tot).as_long()


def analyze_25x25_weight(w: int, z24_25_ub: int, symmetric: bool = False):
    min_deg = w - z24_25_ub
    # Two rows sharing s cols: min_deg * s <= 2*s + 2*(25-2) = 2s + 46
    max_s = 46 // (min_deg - 2) if min_deg > 2 else 25
    print(f"\n--- 25x25 at weight {w} (symmetric={symmetric}, assuming z(24,25)<={z24_25_ub}) ---")
    print(f"  Min line degree d >= {w} - {z24_25_ub} = {min_deg}")
    print(f"  Max shared columns/rows between two lines: s <= floor(46 / {min_deg - 2}) = {max_s}")

    # For each line degree d in [min_deg, 25], compute max load on 24 remaining lines
    # using triple packing with block size <= max_s and point load >= min_deg - 1
    load_ub = {}
    for d in range(min_deg, 26):
        max_n5 = 11 if (d == 11 and max_s == 5) else None
        ub_d = max_load_triple_packing(d, 24, max_s, min_deg - 1, max_n5=max_n5)
        load_ub[d] = ub_d

    print("  Triple-packing load upper bounds L_d (for 24 blocks, size <= max_s, pt load >= min_deg-1):")
    for d in range(min_deg, 17):
        if load_ub[d] >= 0:
            print(f"    d={d:2d}: L_{d} <= {load_ub[d]}  (avg col deg on support <= {(load_ub[d] + d)/d:.3f})")

    # Coupled two-sided degree-load LP via Z3
    s = z3.Solver()
    degs = list(range(min_deg, 26))
    r = {d: z3.Int(f"r_{d}") for d in degs}
    c = {d: z3.Int(f"c_{d}") for d in degs}
    for d in degs:
        s.add(r[d] >= 0, c[d] >= 0)
        if load_ub[d] < 0:
            s.add(r[d] == 0, c[d] == 0)
        if symmetric:
            s.add(r[d] == c[d])
    s.add(sum(r.values()) == 25, sum(c.values()) == 25)
    s.add(sum(d * r[d] for d in degs) == w)
    s.add(sum(d * c[d] for d in degs) == w)
    # Row-side triple bound: sum_d C(d, 3) * r_d <= 2 * C(25, 3) = 4600
    s.add(sum(math.comb(d, 3) * r[d] for d in degs) <= 2 * math.comb(25, 3))
    s.add(sum(math.comb(d, 3) * c[d] for d in degs) <= 2 * math.comb(25, 3))

    # Coupled incidence load upper bound:
    # For each row of degree d, sum_{col in row} (c_col - 1) <= load_ub[d],
    # and on the column side each col of degree k contributes (k - 1) to k rows -> sum_k k*(k-1)*c_k
    # Wait: sum_{r} sum_{col in r} (c_col - 1) = sum_col c_col * (c_col - 1) <= sum_d r_d * load_ub[d]!
    s.add(sum(k * (k - 1) * c[k] for k in degs) <= sum(load_ub[d] * r[d] for d in degs if load_ub[d] >= 0))
    s.add(sum(k * (k - 1) * r[k] for k in degs) <= sum(load_ub[d] * c[d] for d in degs if load_ub[d] >= 0))

    res = s.check()
    print(f"  Coupled triple-packing Z3 LP feasibility at weight {w}: {res}")
    if res == z3.sat:
        m = s.model()
        r_prof = {d: m.evaluate(r[d]).as_long() for d in degs if m.evaluate(r[d]).as_long() > 0}
        c_prof = {d: m.evaluate(c[d]).as_long() for d in degs if m.evaluate(c[d]).as_long() > 0}
        print(f"    Sample feasible profile: rows={r_prof}, cols={c_prof}")


def main():
    print("=== 1. Exact Deletion Upper-Bound Ladder from z(24,25;3,3) <= 249 ===")
    old_del = deletion_ladder(240, 250, 30)
    new_del = deletion_ladder(240, 249, 30)

    # Prior published / leaps-in-bounds UBs as of 2026-12-08
    prior_ub = {
        (24, 24): 240,
        (24, 25): 250,
        (25, 25): 260,  # 283 in leaps-in-bounds (Roman), 260 via 1-step deletion from 24x24=240
        (26, 26): 280,  # 302 in leaps-in-bounds (Roman), 280 via deletion
        (27, 27): 301,  # 320 in leaps-in-bounds, 301 via deletion
        (28, 28): 323,  # 341 in leaps-in-bounds, 323 via deletion
        (29, 29): 345,  # 362 in leaps-in-bounds, 345 via deletion
        (30, 30): 368,  # 381 in leaps-in-bounds, 368 via deletion
    }
    leaps_ub = {
        (24, 24): 240, (25, 25): 283, (26, 26): 302, (27, 27): 320,
        (28, 28): 341, (29, 29): 362, (30, 30): 381,
    }

    print(f"{'Size':>8s} | {'Roman':>6s} | {'LeapsUB':>7s} | {'Del(250)':>8s} | {'New(249)':>8s} | {'Gain vs Leaps / Del':>20s}")
    print("-" * 72)
    keys = [(24, 24), (24, 25), (25, 25), (25, 26), (26, 26), (26, 27), (27, 27),
            (27, 28), (28, 28), (28, 29), (29, 29), (29, 30), (30, 30)]
    for (m, n) in keys:
        rb = roman_bound(m, n, 3, 3)
        lub = leaps_ub.get((m, n), "-")
        oub = old_del[(m, n)]
        nub = new_del[(m, n)]
        gain_del = oub - nub
        gain_leaps = (lub - nub) if isinstance(lub, int) else "-"
        print(f"{m:2d}x{n:2d}   | {rb:6d} | {str(lub):>7s} | {oub:8d} | {nub:8d} | -{gain_del} vs del, -{gain_leaps} vs leaps")

    # 2. Analyze 25x25 weight 259
    analyze_25x25_weight(259, 249, symmetric=False)
    analyze_25x25_weight(259, 249, symmetric=True)


if __name__ == "__main__":
    main()
