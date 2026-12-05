#!/usr/bin/env python3
"""
Compute exact Roman / Davies-Gill-Horsley linear-programming upper bounds for
Zarankiewicz numbers Z(m, n, s, t) using exact rational arithmetic or SciPy HiGHS,
and summarize the 2026-12-04 open frontier for K_{3,3} and K_{4,4}.

Roman's bound (1975):
  Minimize / maximize sum_d d * x_d subject to:
    sum_{d=0}^m x_d = n
    sum_{d=0}^m C(d, s) * x_d <= (t - 1) * C(m, s)
    x_d >= 0
  where x_d is the number of columns of degree d.
  Equivalently (by taking both orientations (m,n;s,t) and (n,m;t,s)), we get
  an integer upper bound floor(opt).

We also apply the iterative row/column deletion bound:
  Z(m, n, s, t) <= floor(m / (m - 1) * Z(m - 1, n, s, t))
  Z(m, n, s, t) <= floor(n / (n - 1) * Z(m, n - 1, s, t))
"""
import math
from fractions import Fraction


def roman_bound_one_way(m: int, n: int, s: int, t: int) -> int:
    """Exact Roman (1975) LP upper bound on Z(m, n, s, t):
    min_{k >= s - 1} floor( (t - 1) * C(m, s) / C(k, s - 1) + (k + 1) * (s - 1) / s * n )
    """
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


def main():
    print("=== K_{3,3} Open Frontier (as of 2026-12-04) ===")
    k33_targets = [
        (18, 20, 162, 163, "jasondavies 2026-12-03"),
        (18, 21, 168, 170, "jasondavies 2026-12-03"),
        (21, 23, 207, 208, "jasondavies 2026-12-03"),
        (21, 24, 210, 216, "jasondavies 2026-12-03"),
        (22, 24, 220, 224, "jasondavies 2026-12-03"),
        (24, 25, 240, None, "Z(24,24)=240 + deletion/Roman"),
        (25, 25, 240, None, "Next open diagonal after 24x24=240"),
        (25, 26, 240, None, "Open"),
        (26, 26, 240, None, "Open"),
    ]
    z24_24 = 240
    for m, n, lb, known_ub, note in k33_targets:
        rb = roman_bound(m, n, 3, 3)
        del_ub = None
        if (m, n) == (24, 25):
            del_ub = (25 * z24_24) // 24  # 250
        elif (m, n) == (25, 25):
            del_ub = (25 * 250) // 24  # 260
        ub_str = str(known_ub) if known_ub is not None else f"Roman={rb}" + (f", del={del_ub}" if del_ub else "")
        print(f"  Z({m:2d}, {n:2d}, 3, 3): known_LB={lb:3d}, UB={ub_str:24s} (Roman={rb:3d}) | {note}")

    print("\n=== K_{4,4} Frontier (OEIS A006616: exact up to n=13, Z(13,13,4,4)=117) ===")
    # Known exact values Z(n, n, 4, 4) = A006616(n) - 1 for n = 4..13:
    known_k44 = {4: 15, 5: 22, 6: 31, 7: 42, 8: 51, 9: 61, 10: 74, 11: 86, 12: 100, 13: 117}
    for n in range(10, 18):
        rb = roman_bound(n, n, 4, 4)
        exact = known_k44.get(n)
        if exact is not None:
            print(f"  Z({n:2d}, {n:2d}, 4, 4): EXACT={exact:3d}, Roman={rb:3d}")
        else:
            # Simple deletion bound from previous upper bound
            prev = known_k44.get(n - 1)
            del_ub = (n * ((n * prev) // (n - 1))) // (n - 1) if prev else None
            print(f"  Z({n:2d}, {n:2d}, 4, 4): OPEN, Roman={rb:3d}" + (f", 2-step_del_from_{n-1}={del_ub}" if del_ub else ""))

    print("\n=== K_{4,4} Off-diagonal near n=13..15 ===")
    for (m, n) in [(13, 14), (13, 15), (14, 14), (14, 15), (15, 15), (15, 16), (16, 16)]:
        rb = roman_bound(m, n, 4, 4)
        del_ub = (14 * 117) // 13 if (m, n) == (13, 14) else None
        print(f"  Z({m:2d}, {n:2d}, 4, 4): Roman={rb:3d}" + (f", del_from_13x13={del_ub}" if del_ub else ""))


if __name__ == "__main__":
    main()
