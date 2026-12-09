#!/usr/bin/env python3
"""Extract minimal DAG and strictly verified exact integer Farkas certificates
for all 23 Zarankiewicz upper bounds (4 DGH + 19 recursive neighborhood-load).
"""
from __future__ import annotations

import math
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple
import z3


def z3_fraction(val) -> Fraction:
    return Fraction(val.numerator_as_long(), val.denominator_as_long())


def nat_choose(n: int, k: int) -> int:
    if n < 0 or k < 0 or k > n:
        return 0
    return math.comb(n, k)


def dgh_params(m: int, t: int, v: int, k: int) -> Tuple[int, int, int, int]:
    assert 1 <= v < t <= k <= m
    D = nat_choose(k - v, t - v)
    R = (t - 1) * nat_choose(m - v, t - v)
    return D, R, R // D, R % D


def dgh_coeff(m: int, t: int, v: int, k: int, d: int) -> int:
    D, _, _, alpha = dgh_params(m, t, v, k)
    sub = d - v if d >= v else 0
    if d < k:
        return (nat_choose(sub, t - v) - alpha) * nat_choose(d, v)
    return (D - alpha) * nat_choose(d, v)


def dgh_rhs(m: int, t: int, v: int, k: int) -> int:
    D, _, c0, alpha = dgh_params(m, t, v, k)
    return nat_choose(m, v) * (D - alpha) * c0


def roman_asym_best(m: int, n: int, s: int, t: int) -> int:
    if m == 0 or n == 0:
        return 0
    best = m * n
    if s == 1:
        best = min(best, m * (t - 1))
    if t == 1:
        best = min(best, n * (s - 1))
    if s >= 2 and t >= 1:
        for k in range(s - 1, m + 1):
            val = ((t - 1) * nat_choose(m, s) + n * ((s - 1) * nat_choose(k + 1, s))) // nat_choose(k, s - 1)
            if val < best:
                best = val
    if t >= 2 and s >= 1:
        for k in range(t - 1, n + 1):
            val = ((s - 1) * nat_choose(n, t) + m * ((t - 1) * nat_choose(k + 1, t))) // nat_choose(k, t - 1)
            if val < best:
                best = val
    return best


def dgh_22_ub(m: int, n: int) -> Tuple[int, List[int]]:
    if m < 2 or n < 2:
        return roman_asym_best(m, n, 2, 2), []
    opt = z3.Optimize()
    x = [z3.Real(f"x_{d}") for d in range(m + 1)]
    for d in range(m + 1):
        opt.add(x[d] >= 0)
    opt.add(z3.Sum(x) == n)
    opt.add(z3.Sum([nat_choose(d, 2) * x[d] for d in range(m + 1)]) <= nat_choose(m, 2))
    r_ub = roman_asym_best(m, n, 2, 2)
    k_mid = max(2, r_ub // max(1, n))
    ks = [k for k in range(max(2, k_mid - 1), min(m, k_mid + 2) + 1)]
    for k in ks:
        cs = [dgh_coeff(m, 2, 1, k, d) for d in range(m + 1)]
        rhs = dgh_rhs(m, 2, 1, k)
        opt.add(z3.Sum([cs[d] * x[d] for d in range(m + 1)]) <= rhs)
    W = z3.Sum([d * x[d] for d in range(m + 1)])
    opt.maximize(W)
    assert opt.check() == z3.sat
    val = opt.model().evaluate(W, model_completion=True)
    return val.numerator_as_long() // val.denominator_as_long(), ks


def lp_2sided_val(m: int, n: int, s: int, t: int, L_row: Sequence[int], L_col: Sequence[int]) -> int:
    if m == n and s == t:
        opt = z3.Optimize()
        p = [z3.Real(f"p_{r}") for r in range(n + 1)]
        for r in range(n + 1):
            opt.add(p[r] >= 0)
        opt.add(z3.Sum(p) == n)
        opt.add(z3.Sum([(r * (r - 1) - L_row[r]) * p[r] for r in range(n + 1)]) <= 0)
        opt.add(z3.Sum([nat_choose(r, s) * p[r] for r in range(n + 1)]) <= (t - 1) * nat_choose(n, s))
        W = z3.Sum([r * p[r] for r in range(n + 1)])
        opt.maximize(W)
        assert opt.check() == z3.sat
        val = opt.model().evaluate(W, model_completion=True)
        return val.numerator_as_long() // val.denominator_as_long()
    opt = z3.Optimize()
    mr = [z3.Real(f"mr_{r}") for r in range(n + 1)]
    nc = [z3.Real(f"nc_{c}") for c in range(m + 1)]
    for r in range(n + 1):
        opt.add(mr[r] >= 0)
    for c in range(m + 1):
        opt.add(nc[c] >= 0)
    opt.add(z3.Sum(mr) == m, z3.Sum(nc) == n)
    Wr = z3.Sum([r * mr[r] for r in range(n + 1)])
    Wc = z3.Sum([c * nc[c] for c in range(m + 1)])
    opt.add(Wr == Wc)
    opt.add(z3.Sum([c * (c - 1) * nc[c] for c in range(m + 1)]) <= z3.Sum([L_row[r] * mr[r] for r in range(n + 1)]))
    opt.add(z3.Sum([r * (r - 1) * mr[r] for r in range(n + 1)]) <= z3.Sum([L_col[c] * nc[c] for c in range(m + 1)]))
    opt.add(z3.Sum([nat_choose(c, s) * nc[c] for c in range(m + 1)]) <= (t - 1) * nat_choose(m, s))
    opt.add(z3.Sum([nat_choose(r, t) * mr[r] for r in range(n + 1)]) <= (s - 1) * nat_choose(n, t))
    opt.maximize(Wr)
    assert opt.check() == z3.sat
    val = opt.model().evaluate(Wr, model_completion=True)
    return val.numerator_as_long() // val.denominator_as_long()


# Full DP
memo: Dict[Tuple[int, int, int, int], int] = {}
just: Dict[Tuple[int, int, int, int], tuple] = {}


def z_ub(m: int, n: int, s: int, t: int) -> int:
    if (m, s) > (n, t):
        return z_ub(n, m, t, s)
    key = (m, n, s, t)
    if key in memo:
        return memo[key]
    best = roman_asym_best(m, n, s, t)
    how: tuple = ("romanBest",)
    if m == 0 or n == 0 or s == 1 or t == 1 or m < s or n < t:
        memo[key], just[key] = best, how
        return best
    if s == 2 and t == 2:
        d1, ks1 = dgh_22_ub(m, n)
        if d1 < best:
            best, how = d1, ("dgh22", ks1)
        d2, ks2 = dgh_22_ub(n, m)
        if d2 < best:
            best, how = d2, ("dgh22T", ks2)
    if m > s:
        u1 = (m * z_ub(m - 1, n, s, t)) // (m - 1)
        if u1 < best:
            best, how = u1, ("rowDel", (m - 1, n, s, t))
    if n > t:
        u2 = (n * z_ub(m, n - 1, s, t)) // (n - 1)
        if u2 < best:
            best, how = u2, ("colDel", (m, n - 1, s, t))
    if s >= 2 and t >= 2 and (s >= 3 or t >= 3):
        Lr = [z_ub(m - 1, r, s - 1, t) for r in range(n + 1)]
        Lc = [z_ub(n - 1, c, t - 1, s) for c in range(m + 1)]
        u_lp = lp_2sided_val(m, n, s, t, Lr, Lc)
        if u_lp < best:
            best = u_lp
            how = ("neighSq" if (m == n and s == t) else "neighRect", Lr, Lc)
    memo[key], just[key] = best, how
    return best


def extract_dgh22_farkas(m: int, n: int, u: int, ks: Sequence[int]):
    U = u + 1
    rows_A = [[nat_choose(d, 2) for d in range(m + 1)]]
    rows_R = [nat_choose(m, 2)]
    names = [("base", 2)]
    for k in ks:
        rows_A.append([dgh_coeff(m, 2, 1, k, d) for d in range(m + 1)])
        rows_R.append(dgh_rhs(m, 2, 1, k))
        names.append(("dgh", 2, 1, k))
    r = len(rows_A)
    s_r = z3.Solver()
    ln_r = z3.Real("ln")
    mu_r = [z3.Real(f"mu_{i}") for i in range(r)]
    for i in range(r):
        s_r.add(mu_r[i] >= 0)
    for d in range(m + 1):
        s_r.add(z3.RealVal(d) + ln_r <= z3.Sum([mu_r[i] * rows_A[i][d] for i in range(r)]))
    s_r.add(z3.Sum([mu_r[i] * rows_R[i] for i in range(r)]) < z3.RealVal(U) + ln_r * n)
    assert s_r.check() == z3.sat

    opt = z3.Optimize()
    opt.set("timeout", 400)
    ld = z3.Int("ld")
    ln = z3.Int("ln")
    mu = [z3.Int(f"m_{i}") for i in range(r)]
    opt.add(ld >= 1)
    for i in range(r):
        opt.add(mu[i] >= 0)
    for d in range(m + 1):
        opt.add(ld * d + ln <= z3.Sum([mu[i] * rows_A[i][d] for i in range(r)]))
    opt.add(z3.Sum([mu[i] * rows_R[i] for i in range(r)]) <= ld * U + ln * n - 1)
    opt.minimize(ld + z3.Sum(mu))
    if opt.check() == z3.sat:
        mdl = opt.model()
        ld_v = mdl[ld].as_long()
        ln_v = mdl[ln].as_long()
        ms_v = [mdl[mu[i]].as_long() for i in range(r)]
    else:
        mdl = s_r.model()
        f_ln = z3_fraction(mdl.evaluate(ln_r, model_completion=True))
        f_ms = [z3_fraction(mdl.evaluate(mu_r[i], model_completion=True)) for i in range(r)]
        lcm_d = math.lcm(f_ln.denominator, *[f.denominator for f in f_ms])
        ld_v, ln_v, ms_v = lcm_d, int(f_ln * lcm_d), [int(f * lcm_d) for f in f_ms]
    g = math.gcd(ld_v, abs(ln_v), *ms_v)
    ld_v, ln_v, ms_v = ld_v // g, ln_v // g, [v // g for v in ms_v]
    items = [(mv, nm) for mv, nm in zip(ms_v, names) if mv > 0]
    # Strict verify
    for d in range(m + 1):
        rhs_d = sum(mv * (nat_choose(d, 2) if nm[0] == "base" else dgh_coeff(m, 2, 1, nm[3], d)) for mv, nm in items)
        assert ld_v * d + ln_v <= rhs_d
    rhs_tot = sum(mv * (nat_choose(m, 2) if nm[0] == "base" else dgh_rhs(m, 2, 1, nm[3])) for mv, nm in items)
    assert rhs_tot < ld_v * U + ln_v * n
    return ld_v, ln_v, items


def extract_neigh_sq_farkas(n: int, t: int, u: int, L: Sequence[int]):
    U = u + 1
    opt = z3.Optimize()
    opt.set("timeout", 400)
    ld = z3.Int("ld")
    ln = z3.Int("ln")
    mu_l = z3.Int("mu_l")
    mu_b = z3.Int("mu_b")
    opt.add(ld >= 1, mu_l >= 0, mu_b >= 0)
    for d in range(n + 1):
        opt.add(ld * d + ln <= mu_l * (d * (d - 1) - L[d]) + mu_b * nat_choose(d, t))
    base_rhs = (t - 1) * nat_choose(n, t)
    opt.add(mu_b * base_rhs <= ld * U + ln * n - 1)
    opt.minimize(ld + mu_l + mu_b)
    if opt.check() == z3.sat:
        mdl = opt.model()
        ld_v, ln_v, ml_v, mb_v = mdl[ld].as_long(), mdl[ln].as_long(), mdl[mu_l].as_long(), mdl[mu_b].as_long()
    else:
        s_r = z3.Solver()
        ln_r, ml_r, mb_r = z3.Real("ln"), z3.Real("ml"), z3.Real("mb")
        s_r.add(ml_r >= 0, mb_r >= 0)
        for d in range(n + 1):
            s_r.add(z3.RealVal(d) + ln_r <= ml_r * (d * (d - 1) - L[d]) + mb_r * nat_choose(d, t))
        s_r.add(mb_r * base_rhs < z3.RealVal(U) + ln_r * n)
        assert s_r.check() == z3.sat
        mdl = s_r.model()
        f_ln = z3_fraction(mdl.evaluate(ln_r, model_completion=True))
        f_ml = z3_fraction(mdl.evaluate(ml_r, model_completion=True))
        f_mb = z3_fraction(mdl.evaluate(mb_r, model_completion=True))
        lcm_d = math.lcm(f_ln.denominator, f_ml.denominator, f_mb.denominator)
        ld_v, ln_v, ml_v, mb_v = lcm_d, int(f_ln * lcm_d), int(f_ml * lcm_d), int(f_mb * lcm_d)
    g = math.gcd(ld_v, abs(ln_v), ml_v, mb_v)
    ld_v, ln_v, ml_v, mb_v = ld_v // g, ln_v // g, ml_v // g, mb_v // g
    assert ld_v >= 0 and ml_v >= 0 and mb_v >= 0
    for d in range(n + 1):
        assert ld_v * d + ln_v <= ml_v * (d * (d - 1) - L[d]) + mb_v * nat_choose(d, t)
    assert mb_v * base_rhs < ld_v * U + ln_v * n
    return ld_v, ln_v, ml_v, mb_v


def extract_neigh_rect_farkas(m: int, n: int, s: int, t: int, u: int, Lr: Sequence[int], Lc: Sequence[int]):
    U = u + 1
    opt = z3.Optimize()
    opt.set("timeout", 400)
    lam_wr = z3.Int("lam_wr")
    lam_wc = z3.Int("lam_wc")
    lam_m = z3.Int("lam_m")
    lam_n = z3.Int("lam_n")
    mu_lr = z3.Int("mu_lr")
    mu_lc = z3.Int("mu_lc")
    mu_br = z3.Int("mu_br")
    mu_bc = z3.Int("mu_bc")
    opt.add(lam_wr + lam_wc >= 1, lam_wr >= 0, lam_wc >= 0)
    opt.add(mu_lr >= 0, mu_lc >= 0, mu_br >= 0, mu_bc >= 0)
    for r in range(n + 1):
        opt.add(lam_wr * r + lam_m <= mu_lc * r * (r - 1) - mu_lr * Lr[r] + mu_br * nat_choose(r, t))
    for c in range(m + 1):
        opt.add(lam_wc * c + lam_n <= mu_lr * c * (c - 1) - mu_lc * Lc[c] + mu_bc * nat_choose(c, s))
    rhs_r = (s - 1) * nat_choose(n, t)
    rhs_c = (t - 1) * nat_choose(m, s)
    opt.add(mu_br * rhs_r + mu_bc * rhs_c <= (lam_wr + lam_wc) * U + lam_m * m + lam_n * n - 1)
    opt.minimize(lam_wr + lam_wc + mu_lr + mu_lc + mu_br + mu_bc)
    if opt.check() == z3.sat:
        mdl = opt.model()
        vals = [mdl[v].as_long() for v in (lam_wr, lam_wc, lam_m, lam_n, mu_lr, mu_lc, mu_br, mu_bc)]
    else:
        s_r = z3.Solver()
        lwr, lwc, lm, ln, mlr, mlc, mbr, mbc = [
            z3.Real(nm) for nm in ("lwr", "lwc", "lm", "ln", "mlr", "mlc", "mbr", "mbc")
        ]
        s_r.add(lwr + lwc == 1, mlr >= 0, mlc >= 0, mbr >= 0, mbc >= 0)
        for r in range(n + 1):
            s_r.add(lwr * r + lm <= mlc * r * (r - 1) - mlr * Lr[r] + mbr * nat_choose(r, t))
        for c in range(m + 1):
            s_r.add(lwc * c + ln <= mlr * c * (c - 1) - mlc * Lc[c] + mbc * nat_choose(c, s))
        s_r.add(mbr * rhs_r + mbc * rhs_c < U + lm * m + ln * n)
        assert s_r.check() == z3.sat
        mdl = s_r.model()
        fs = [z3_fraction(mdl.evaluate(v, model_completion=True)) for v in (lwr, lwc, lm, ln, mlr, mlc, mbr, mbc)]
        lcm_d = math.lcm(*[f.denominator for f in fs])
        vals = [int(f * lcm_d) for f in fs]
    g = math.gcd(*[abs(v) for v in vals])
    vals = [v // g for v in vals]
    lwr_v, lwc_v, lm_v, ln_v, mlr_v, mlc_v, mbr_v, mbc_v = vals
    assert lwr_v + lwc_v >= 0 and mlr_v >= 0 and mlc_v >= 0 and mbr_v >= 0 and mbc_v >= 0
    for r in range(n + 1):
        assert lwr_v * r + lm_v <= mlc_v * r * (r - 1) - mlr_v * Lr[r] + mbr_v * nat_choose(r, t)
    for c in range(m + 1):
        assert lwc_v * c + ln_v <= mlr_v * c * (c - 1) - mlc_v * Lc[c] + mbc_v * nat_choose(c, s)
    assert mbr_v * rhs_r + mbc_v * rhs_c < (lwr_v + lwc_v) * U + lm_v * m + ln_v * n
    return tuple(vals)


def canon(m: int, n: int, s: int, t: int) -> Tuple[int, int, int, int]:
    return (n, m, t, s) if (m, s) > (n, t) else (m, n, s, t)


def main() -> None:
    targets = [
        (7, 3), (10, 3), (13, 3), (14, 3), (15, 3),
        (25, 3), (26, 3), (27, 3), (28, 3), (29, 3), (30, 3),
        (10, 4), (15, 4), (16, 4), (17, 4), (18, 4),
        (15, 5), (16, 5), (18, 5),
    ]
    for n, t in targets:
        z_ub(n, n, t, t)

    # Collapse rowDel/colDel chains and prune neighSq/neighRect
    pruned: Dict[Tuple[int, int, int, int], tuple] = {}

    def build_pruned(key: Tuple[int, int, int, int]) -> None:
        key = canon(*key)
        if key in pruned:
            return
        m, n, s, t = key
        u = memo[key]
        h = just[key]
        if h[0] == "romanBest":
            # Nothing needed in DAG unless directly referenced!
            pruned[key] = ("romanBest",)
            return
        if h[0] == "rowDel":
            cur = key
            steps = 0
            while canon(*cur) in just and just[canon(*cur)][0] == "rowDel":
                c = canon(*cur)
                if cur == c:
                    cur = just[c][1]
                    steps += 1
                else:
                    # cur was transpose of c, so rowDel on c is colDel on cur; break chain cleanly
                    break
            if steps > 0:
                base_c = canon(*cur)
                build_pruned(base_c)
                pruned[key] = ("rowDelChain", steps, cur)
                return
        if h[0] == "colDel":
            cur = key
            steps = 0
            while canon(*cur) in just and just[canon(*cur)][0] == "colDel":
                c = canon(*cur)
                if cur == c:
                    cur = just[c][1]
                    steps += 1
                else:
                    break
            if steps > 0:
                base_c = canon(*cur)
                build_pruned(base_c)
                pruned[key] = ("colDelChain", steps, cur)
                return
        if h[0] in ("dgh22", "dgh22T"):
            pruned[key] = h
            return
        assert h[0] in ("neighSq", "neighRect")
        Lr = list(h[1])
        Lc = list(h[2])
        for r in range(n + 1):
            rb = roman_asym_best(m - 1, r, s - 1, t)
            if Lr[r] < rb:
                old = Lr[r]
                Lr[r] = rb
                if lp_2sided_val(m, n, s, t, Lr, Lc) > u:
                    Lr[r] = old
        if h[0] == "neighRect":
            for c in range(m + 1):
                cb = roman_asym_best(n - 1, c, t - 1, s)
                if Lc[c] < cb:
                    old = Lc[c]
                    Lc[c] = cb
                    if lp_2sided_val(m, n, s, t, Lr, Lc) > u:
                        Lc[c] = old
        ovR = []
        ovC = []
        for r in range(n + 1):
            rb = roman_asym_best(m - 1, r, s - 1, t)
            if Lr[r] < rb:
                subk = canon(m - 1, r, s - 1, t)
                build_pruned(subk)
                ovR.append((r, subk))
        if h[0] == "neighRect":
            for c in range(m + 1):
                cb = roman_asym_best(n - 1, c, t - 1, s)
                if Lc[c] < cb:
                    subk = canon(n - 1, c, t - 1, s)
                    build_pruned(subk)
                    ovC.append((c, subk))
        pruned[key] = (h[0], Lr, Lc, ovR, ovC)

    for n, t in targets:
        build_pruned((n, n, t, t))

    # Topological sort (dependencies before dependents), omitting raw romanBest unless referenced (it's implicit)
    order: List[Tuple[int, int, int, int]] = []
    seen = set()

    def topo(key: Tuple[int, int, int, int]) -> None:
        key = canon(*key)
        if key in seen:
            return
        seen.add(key)
        p = pruned[key]
        if p[0] in ("rowDelChain", "colDelChain"):
            base_c = canon(*p[2])
            if pruned[base_c][0] != "romanBest":
                topo(base_c)
        elif p[0] in ("neighSq", "neighRect"):
            for _, subk in p[3]:
                if pruned[subk][0] != "romanBest":
                    topo(subk)
            for _, subk in p[4]:
                if pruned[subk][0] != "romanBest":
                    topo(subk)
        if p[0] != "romanBest":
            order.append(key)

    for n, t in targets:
        topo((n, n, t, t))

    print(f"Collapsed & pruned DAG size (excluding inline romanBest): {len(order)}")

    # Extract certificates and format reversed Lean table
    # Wait: in rev = list(reversed(order)), entry order[k] is at rev_idx = N - 1 - k.
    # When checking order[k], rest = rev[N - k:], so order[j] (j < k) is at offset k - 1 - j in rest!
    N = len(order)
    pos_in_order = {k: i for i, k in enumerate(order)}
    lean_entries = []

    for i, key in enumerate(order):
        m, n, s, t = key
        u = memo[key]
        p = pruned[key]
        if p[0] == "rowDelChain":
            _, steps, raw_base = p
            bm, bn, bs, bt = raw_base
            assert bm + steps == m and bn == n and bs == s and bt == t
            base_c = canon(*raw_base)
            # Verify iterRowDel in Python
            cur_u = memo[base_c]
            cm = bm
            for _ in range(steps):
                cur_u = ((cm + 1) * cur_u) // cm
                cm += 1
            assert cur_u == u
            if pruned[base_c][0] == "romanBest":
                lean_entries.append(f"  {{ m := {m}, n := {n}, s := {s}, t := {t}, u := {u}, step := .rowDelRoman {bm} {steps} }}")
            else:
                j = pos_in_order[base_c]
                off = i - 1 - j
                lean_entries.append(f"  {{ m := {m}, n := {n}, s := {s}, t := {t}, u := {u}, step := .rowDel {steps} {off} }}")
        elif p[0] == "colDelChain":
            _, steps, raw_base = p
            bm, bn, bs, bt = raw_base
            assert bm == m and bn + steps == n and bs == s and bt == t
            base_c = canon(*raw_base)
            cur_u = memo[base_c]
            cn = bn
            for _ in range(steps):
                cur_u = ((cn + 1) * cur_u) // cn
                cn += 1
            assert cur_u == u
            if pruned[base_c][0] == "romanBest":
                lean_entries.append(f"  {{ m := {m}, n := {n}, s := {s}, t := {t}, u := {u}, step := .colDelRoman {bn} {steps} }}")
            else:
                j = pos_in_order[base_c]
                off = i - 1 - j
                lean_entries.append(f"  {{ m := {m}, n := {n}, s := {s}, t := {t}, u := {u}, step := .colDel {steps} {off} }}")
        elif p[0] == "dgh22":
            ld_v, ln_v, items = extract_dgh22_farkas(m, n, u, p[1])
            item_s = ", ".join(
                f"({mv}, .base 2)" if nm[0] == "base" else f"({mv}, .dgh 2 1 {nm[3]})"
                for mv, nm in items
            )
            lean_entries.append(f"  {{ m := {m}, n := {n}, s := 2, t := 2, u := {u}, step := .dgh22 {ld_v} ({ln_v}) [{item_s}] }}")
        elif p[0] == "dgh22T":
            ld_v, ln_v, items = extract_dgh22_farkas(n, m, u, p[1])
            item_s = ", ".join(
                f"({mv}, .base 2)" if nm[0] == "base" else f"({mv}, .dgh 2 1 {nm[3]})"
                for mv, nm in items
            )
            lean_entries.append(f"  {{ m := {m}, n := {n}, s := 2, t := 2, u := {u}, step := .dgh22T {ld_v} ({ln_v}) [{item_s}] }}")
        elif p[0] == "neighSq":
            _, Lr, _, ovR, _ = p
            assert m == n and s == t
            ld_v, ln_v, ml_v, mb_v = extract_neigh_sq_farkas(n, t, u, Lr)
            ov_s = ", ".join(f"({r}, {i - 1 - pos_in_order[subk]})" for r, subk in ovR)
            lean_entries.append(
                f"  {{ m := {m}, n := {n}, s := {s}, t := {t}, u := {u}, "
                f"step := .neighSq {ld_v} ({ln_v}) {ml_v} {mb_v} [{ov_s}] }}"
            )
        elif p[0] == "neighRect":
            _, Lr, Lc, ovR, ovC = p
            lwr_v, lwc_v, lm_v, ln_v, mlr_v, mlc_v, mbr_v, mbc_v = extract_neigh_rect_farkas(m, n, s, t, u, Lr, Lc)
            ovr_s = ", ".join(f"({r}, {i - 1 - pos_in_order[subk]})" for r, subk in ovR)
            ovc_s = ", ".join(f"({c}, {i - 1 - pos_in_order[subk]})" for c, subk in ovC)
            lean_entries.append(
                f"  {{ m := {m}, n := {n}, s := {s}, t := {t}, u := {u}, "
                f"step := .neighRect ({lwr_v}) ({lwc_v}) ({lm_v}) ({ln_v}) {mlr_v} {mlc_v} {mbr_v} {mbc_v} [{ovr_s}] [{ovc_s}] }}"
            )

    rev_entries = list(reversed(lean_entries))
    out_path = Path(r"C:\Users\ta1ma\.gemini\antigravity\brain\3b80f7a6-58e9-45bd-98b9-34bec59b587f\scratch\asym_table.lean.txt")
    lines = ["private def asymTable : List AsymEntry := ["]
    for idx, ent in enumerate(rev_entries):
        comma = "," if idx + 1 < len(rev_entries) else ""
        lines.append(ent + comma)
    lines.append("]")
    lines.append("")
    for n, t in targets:
        k = (n, n, t, t)
        u = memo[k]
        rev_idx = N - 1 - pos_in_order[k]
        lines.append(f"public theorem upper_{n}_{t}_{u} : UpperBound {n} {t} {u} := asym_table_cert {rev_idx} rfl")
    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Wrote {len(rev_entries)} Lean entries and {len(targets)} target theorems to {out_path}")


if __name__ == "__main__":
    main()
