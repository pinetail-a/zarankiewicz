#!/usr/bin/env python3
"""
Z3 Exact-SAT Large Neighborhood Search (LNS) for Zarankiewicz numbers Z(n, n, s, t).

Selects k in {2, 3, 4} rows (or columns via transposition) as free variables and solves
the exact K_{s,t}-free reconstruction problem using Z3 5.1.0 with:
  - Inclusion-maximal fixed-row intersection masks to minimize constraints.
  - Exact weight targets (old_sub_ones + 1 for strict improvement, or diversification
    with minimum Hamming distance >= min_hamming at equal weight to escape local basins).
  - Independent full-matrix verification before accepting any SAT solution.

Usage:
  python scripts/z_sat_lns.py <n> <s> <t> <time_sec> <workers> <out_file> <seed_file> [k_list]
Example:
  python scripts/z_sat_lns.py 14 4 4 60 8 examples/zarankiewicz_witnesses/_lns_14.txt examples/zarankiewicz_witnesses/z_14_14_4_4.txt 3,4
"""
import itertools
import multiprocessing as mp
import os
import random
import sys
import time
from pathlib import Path
import z3


def load_matrix_masks(path: str, n: int) -> list[int]:
    rows = []
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            mask = 0
            for c, ch in enumerate(line):
                if ch == "1":
                    mask |= 1 << c
            rows.append(mask)
    if len(rows) != n:
        raise ValueError(f"Expected {n} rows in {path}, got {len(rows)}")
    return rows


def save_matrix_masks(rows: list[int], n: int, path: str) -> None:
    tmp = f"{path}.tmp.{os.getpid()}"
    with open(tmp, "w", encoding="utf-8") as f:
        for r in rows:
            f.write("".join("1" if (r >> c) & 1 else "0" for c in range(n)) + "\n")
    os.replace(tmp, path)


def transpose_masks(rows: list[int], n: int) -> list[int]:
    cols = [0] * n
    for r, mask in enumerate(rows):
        m = mask
        while m:
            lsb = m & -m
            c = lsb.bit_length() - 1
            cols[c] |= 1 << r
            m ^= lsb
    return cols


def verify_full_k_free(rows: list[int], s: int, t: int) -> tuple[bool, int]:
    for comb in itertools.combinations(rows, s):
        inter = comb[0]
        for r in comb[1:]:
            inter &= r
        if inter.bit_count() >= t:
            return False, -1
    return True, sum(r.bit_count() for r in rows)


def asymmetry_pairs(rows: list[int], n: int) -> int:
    diff = 0
    for i in range(n):
        for j in range(i + 1, n):
            if ((rows[i] >> j) & 1) != ((rows[j] >> i) & 1):
                diff += 1
    return diff


def maximal_intersection_masks(fixed_rows: list[int], count_fixed: int, t: int, n: int) -> list[int]:
    """
    Compute all intersections of `count_fixed` rows from `fixed_rows` with popcount >= t,
    then remove any mask that is a subset of another kept mask.
    """
    if count_fixed == 0:
        return [(1 << n) - 1]
    raw = set()
    if count_fixed == 1:
        for m in fixed_rows:
            if m.bit_count() >= t:
                raw.add(m)
    elif count_fixed == 2:
        nf = len(fixed_rows)
        for i in range(nf):
            ri = fixed_rows[i]
            if ri.bit_count() < t:
                continue
            for j in range(i + 1, nf):
                inter = ri & fixed_rows[j]
                if inter.bit_count() >= t:
                    raw.add(inter)
    elif count_fixed == 3:
        nf = len(fixed_rows)
        for i in range(nf):
            ri = fixed_rows[i]
            if ri.bit_count() < t:
                continue
            for j in range(i + 1, nf):
                rij = ri & fixed_rows[j]
                if rij.bit_count() < t:
                    continue
                for k in range(j + 1, nf):
                    inter = rij & fixed_rows[k]
                    if inter.bit_count() >= t:
                        raw.add(inter)
    else:
        for comb in itertools.combinations(fixed_rows, count_fixed):
            inter = comb[0]
            for r in comb[1:]:
                inter &= r
                if inter.bit_count() < t:
                    break
            else:
                if inter.bit_count() >= t:
                    raw.add(inter)

    ordered = sorted(raw, key=lambda m: m.bit_count(), reverse=True)
    kept = []
    for m in ordered:
        # Check if m is a subset of any already-kept mask
        if any((m & km) == m for km in kept):
            continue
        kept.append(m)
    return kept


def mask_bits(mask: int) -> list[int]:
    bits = []
    while mask:
        lsb = mask & -mask
        bits.append(lsb.bit_length() - 1)
        mask ^= lsb
    return bits


def solve_rows_lns(
    rows: list[int],
    n: int,
    s: int,
    t: int,
    free_idx: list[int],
    target_sub_ones: int,
    min_hamming: int = 0,
    timeout_ms: int = 2000,
    seed: int = 42,
) -> tuple[str, list[int] | None]:
    """
    Reconstruct rows in `free_idx` (length k) while keeping all other rows fixed.
    Returns (status_str, new_rows_or_None).
    """
    k = len(free_idx)
    free_set = set(free_idx)
    fixed_rows = [rows[i] for i in range(n) if i not in free_set]

    slv = z3.SolverFor("QF_FD")
    slv.set("timeout", timeout_ms)
    slv.set("random_seed", seed)

    x = [[z3.Bool(f"x_{a}_{c}") for c in range(n)] for a in range(k)]

    # Add K_{s,t}-free constraints for r free rows + (s - r) fixed rows, r = 1..min(k, s)
    for r in range(1, min(k, s) + 1):
        fixed_needed = s - r
        masks = maximal_intersection_masks(fixed_rows, fixed_needed, t, n)
        if not masks:
            continue

        if r == 1:
            for m in masks:
                cols = mask_bits(m)
                for a in range(k):
                    slv.add(z3.AtMost(*[x[a][c] for c in cols], t - 1))
        else:
            union_mask = 0
            for m in masks:
                union_mask |= m
            active_cols = mask_bits(union_mask)
            mask_cols_list = [mask_bits(m) for m in masks]

            for tup in itertools.combinations(range(k), r):
                y = {}
                for c in active_cols:
                    yc = z3.Bool(f"y_{r}_{'_'.join(map(str, tup))}_{c}")
                    y[c] = yc
                    # One-way implication: And(x[a][c] for a in tup) => yc
                    slv.add(z3.Or([z3.Not(x[a][c]) for a in tup] + [yc]))
                for cols in mask_cols_list:
                    slv.add(z3.AtMost(*[y[c] for c in cols], t - 1))

    # Target weight in the k free rows
    all_vars = [(x[a][c], 1) for a in range(k) for c in range(n)]
    slv.add(z3.PbGe(all_vars, target_sub_ones))

    # Optional Hamming diversification from current values
    if min_hamming > 0:
        diff_terms = []
        for a, ridx in enumerate(free_idx):
            rmask = rows[ridx]
            for c in range(n):
                if (rmask >> c) & 1:
                    diff_terms.append((z3.Not(x[a][c]), 1))
                else:
                    diff_terms.append((x[a][c], 1))
        slv.add(z3.PbGe(diff_terms, min_hamming))

    res = slv.check()
    if res == z3.sat:
        m = slv.model()
        new_rows = list(rows)
        for a, ridx in enumerate(free_idx):
            rm = 0
            for c in range(n):
                if z3.is_true(m.evaluate(x[a][c], model_completion=True)):
                    rm |= 1 << c
            new_rows[ridx] = rm
        return "sat", new_rows
    elif res == z3.unsat:
        return "unsat", None
    else:
        return "unknown", None


def lns_worker(
    wid: int,
    n: int,
    s: int,
    t: int,
    init_rows: list[int],
    k_choices: list[int],
    deadline: float,
    out_file: str,
    shared_best_val,
    lock,
    stats_queue,
):
    rng = random.Random(100003 * (wid + 1) + int(time.time()) % 1000)
    cur_rows = list(init_rows)
    cur_ones = sum(r.bit_count() for r in cur_rows)
    transposed = (wid % 2 == 1)
    if transposed:
        cur_rows = transpose_masks(cur_rows, n)

    iters = 0
    sat_up = 0
    sat_div = 0
    unsat_cnt = 0
    unk_cnt = 0
    stagnant = 0

    while time.time() < deadline:
        # Sync to global best if another worker improved
        with lock:
            g_best = shared_best_val.value
        if g_best > cur_ones and os.path.exists(out_file):
            try:
                loaded = load_matrix_masks(out_file, n)
                if transposed:
                    loaded = transpose_masks(loaded, n)
                cur_rows = loaded
                cur_ones = sum(r.bit_count() for r in cur_rows)
                stagnant = 0
            except Exception:
                pass

        # Periodically transpose so both rows and columns are reconstructed
        if iters % 3 == 0:
            cur_rows = transpose_masks(cur_rows, n)
            transposed = not transposed

        k = rng.choice(k_choices)
        # Bias slightly toward picking lower-degree or random rows
        if rng.random() < 0.45:
            indexed = sorted(range(n), key=lambda idx: (cur_rows[idx].bit_count(), rng.random()))
            pool = indexed[: min(n, max(k + 3, n // 2))]
            free_idx = sorted(rng.sample(pool, k))
        else:
            free_idx = sorted(rng.sample(range(n), k))

        old_sub = sum(cur_rows[i].bit_count() for i in free_idx)

        # 1. Try strict +1 improvement
        rem_ms = max(200, min(2500 if k <= 3 else 3200, int((deadline - time.time()) * 1000)))
        if rem_ms <= 200:
            break
        status, cand = solve_rows_lns(
            cur_rows, n, s, t, free_idx, old_sub + 1,
            min_hamming=0, timeout_ms=rem_ms, seed=rng.randint(1, 10**8),
        )
        iters += 1
        if status == "sat" and cand is not None:
            ok, w = verify_full_k_free(cand, s, t)
            if not ok:
                raise RuntimeError("INTERNAL ERROR: Z3 SAT solution failed verification!")
            sat_up += 1
            cur_rows = cand
            cur_ones = w
            stagnant = 0
            save_rows = transpose_masks(cur_rows, n) if transposed else list(cur_rows)
            with lock:
                if cur_ones > shared_best_val.value:
                    shared_best_val.value = cur_ones
                    save_matrix_masks(save_rows, n, out_file)
                    asym = asymmetry_pairs(save_rows, n)
                    print(
                        f"[FOUND_LNS w={wid} k={k}] Z({n},{n},{s},{t}) >= {cur_ones} "
                        f"(asym_pairs={asym}, iter={iters})",
                        flush=True,
                    )
            continue
        elif status == "unsat":
            unsat_cnt += 1
        else:
            unk_cnt += 1

        # 2. Equal-weight diversification jump (or temporary -1 step if very stagnant)
        if time.time() >= deadline:
            break
        stagnant += 1
        if stagnant >= 12 and cur_ones >= shared_best_val.value and rng.random() < 0.25:
            target_div = max(0, old_sub - 1)
            min_ham = max(4, 2 * k)
        else:
            target_div = old_sub
            min_ham = rng.choice([6, 8, 10]) if k >= 3 else rng.choice([4, 6])

        rem_ms2 = max(200, min(1500, int((deadline - time.time()) * 1000)))
        if rem_ms2 <= 200:
            break
        d_status, d_cand = solve_rows_lns(
            cur_rows, n, s, t, free_idx, target_div,
            min_hamming=min_ham, timeout_ms=rem_ms2, seed=rng.randint(1, 10**8),
        )
        if d_status == "sat" and d_cand is not None:
            ok, w = verify_full_k_free(d_cand, s, t)
            if not ok:
                raise RuntimeError("INTERNAL ERROR: Z3 diversification failed verification!")
            cur_rows = d_cand
            cur_ones = w
            sat_div += 1
            if target_div < old_sub:
                stagnant = 0

    stats_queue.put((wid, iters, sat_up, sat_div, unsat_cnt, unk_cnt))


def main():
    if len(sys.argv) < 8:
        print(
            "Usage: z_sat_lns.py <n> <s> <t> <time_sec> <workers> <out_file> <seed_file> [k_list]",
            file=sys.stderr,
        )
        sys.exit(1)
    n = int(sys.argv[1])
    s = int(sys.argv[2])
    t = int(sys.argv[3])
    time_sec = float(sys.argv[4])
    workers = int(sys.argv[5])
    out_file = sys.argv[6]
    seed_file = sys.argv[7]
    k_choices = [int(x) for x in sys.argv[8].split(",")] if len(sys.argv) >= 9 else [3, 4]

    init_rows = load_matrix_masks(seed_file, n)
    ok, init_ones = verify_full_k_free(init_rows, s, t)
    if not ok:
        raise ValueError(f"Seed file {seed_file} is not K_{{{s},{t}}}-free!")

    print(
        f"[START_LNS] Z({n},{n},{s},{t}) seed={init_ones} (asym={asymmetry_pairs(init_rows, n)}), "
        f"workers={workers}, k={k_choices}, time={time_sec}s",
        flush=True,
    )

    shared_best = mp.Value("i", init_ones)
    lock = mp.Lock()
    stats_q = mp.Queue()
    deadline = time.time() + time_sec

    procs = []
    for wid in range(workers):
        p = mp.Process(
            target=lns_worker,
            args=(wid, n, s, t, init_rows, k_choices, deadline, out_file, shared_best, lock, stats_q),
        )
        p.start()
        procs.append(p)
    for p in procs:
        p.join()

    tot_iters = tot_up = tot_div = tot_unsat = tot_unk = 0
    while not stats_q.empty():
        _, it, up, dv, un, uk = stats_q.get()
        tot_iters += it
        tot_up += up
        tot_div += dv
        tot_unsat += un
        tot_unk += uk

    print(
        f"[DONE_LNS] Z({n},{n},{s},{t}) best_LB={shared_best.value} | "
        f"iters={tot_iters}, +1_sat={tot_up}, div_sat={tot_div}, unsat={tot_unsat}, unknown={tot_unk}",
        flush=True,
    )


if __name__ == "__main__":
    main()
