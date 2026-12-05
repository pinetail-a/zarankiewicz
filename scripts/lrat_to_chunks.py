#!/usr/bin/env python3
"""
Convert a DIMACS CNF + ASCII LRAT proof (from `cadical --lrat --no-binary --no-factor`)
into 64-step blocks of 64-token 20-bit `Nat` hex chunks for `KernelRUP.checkUnsatGroups`.
"""
import sys


def parse_dimacs(cnf_path: str):
    clauses = []
    with open(cnf_path) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("c") or line.startswith("p"):
                continue
            pos, neg = 0, 0
            for tok in line.split():
                lit = int(tok)
                if lit == 0:
                    clauses.append((pos, neg))
                    pos, neg = 0, 0
                elif lit > 0:
                    pos |= 1 << (lit - 1)
                else:
                    neg |= 1 << (-lit - 1)
    return clauses


def pack_block_tokens(tokens):
    for tok in tokens:
        if tok < 0 or tok >= (1 << 20):
            raise ValueError(f"Token {tok} exceeds 20-bit limit")
    chunks = []
    for i in range(0, len(tokens), 64):
        blk = tokens[i : i + 64]
        if len(blk) < 64:
            blk = blk + [0] * (64 - len(blk))
        val = 0
        for idx, tok in enumerate(blk):
            val |= tok << (20 * idx)
        chunks.append(val)
    return chunks


def convert_lrat_blocks(cnf_clauses, lrat_path: str):
    db = {i + 1: c for i, c in enumerate(cnf_clauses)}
    blocks = []
    cur_tokens = []
    cur_steps = 0
    total_steps = 0

    num_orig = len(cnf_clauses)
    used_orig_mask = 0

    def flush_block():
        nonlocal cur_tokens, cur_steps
        if cur_steps > 0:
            cur_tokens.append(0)  # opcode 0: end of block -> .cont db
            blocks.append(pack_block_tokens(cur_tokens))
            cur_tokens = []
            cur_steps = 0

    with open(lrat_path) as f:
        for raw in f:
            parts = raw.strip().split()
            if not parts or parts[0].startswith("c"):
                continue
            if cur_steps == 63:
                flush_block()

            if len(parts) >= 2 and parts[1] == "d":
                dels = [int(x) for x in parts[2:] if int(x) != 0]
                if not dels:
                    continue
                for did in dels:
                    db.pop(did, None)
                cur_tokens.append(2)
                cur_tokens.append(len(dels))
                cur_tokens.extend(dels)
                cur_steps += 1
                total_steps += 1
            else:
                nums = [int(x) for x in parts]
                cid = nums[0]
                z1 = nums.index(0, 1)
                lits = nums[1:z1]
                z2 = nums.index(0, z1 + 1)
                hints = nums[z1 + 1 : z2]
                if any(h < 0 for h in hints):
                    raise ValueError(f"RAT hint encountered in clause {cid}; pass --no-factor")
                pos_vars = sorted({l - 1 for l in lits if l > 0})
                neg_vars = sorted({-l - 1 for l in lits if l < 0})
                pos_mask = sum(1 << v for v in pos_vars)
                neg_mask = sum(1 << v for v in neg_vars)
                t_m, f_m = neg_mask, pos_mask
                trimmed_hints = []
                reached = False
                for hid in hints:
                    trimmed_hints.append(hid)
                    if 1 <= hid <= num_orig:
                        used_orig_mask |= 1 << hid
                    pos, neg = db[hid]
                    rp = pos ^ (pos & f_m)
                    rn = neg ^ (neg & t_m)
                    if rp == 0 and rn == 0:
                        reached = True
                        break
                    elif rn == 0 and rp != 0 and (rp & (rp - 1)) == 0:
                        t_m |= rp
                    elif rp == 0 and rn != 0 and (rn & (rn - 1)) == 0:
                        f_m |= rn
                    else:
                        raise ValueError(f"Non-unit hint {hid} in clause {cid}")
                if not reached:
                    raise ValueError(f"RUP check failed at clause {cid}")

                cur_tokens.append(1)
                cur_tokens.append(cid)
                cur_tokens.append(len(pos_vars))
                cur_tokens.extend(pos_vars)
                cur_tokens.append(len(neg_vars))
                cur_tokens.extend(neg_vars)
                cur_tokens.append(len(trimmed_hints))
                cur_tokens.extend(trimmed_hints)
                cur_steps += 1
                total_steps += 1
                if pos_mask == 0 and neg_mask == 0:
                    blocks.append(pack_block_tokens(cur_tokens))
                    cur_tokens = []
                    cur_steps = 0
                    break
                db[cid] = (pos_mask, neg_mask)

    return total_steps, used_orig_mask, blocks


def format_lean_blocks(def_name: str, used_mask: int, blocks):
    blk_strs = []
    for blk in blocks:
        inner = ", ".join(f"0x{c:x}" for c in blk)
        blk_strs.append(f"  [{inner}]")
    body = ",\n".join(blk_strs)
    return (
        f"def {def_name}_usedMask : Nat := 0x{used_mask:x}\n\n"
        f"def {def_name}_blocks : List (List Nat) := [\n{body}\n]\n"
    )


if __name__ == "__main__":
    if len(sys.argv) != 4:
        print("usage: lrat_to_chunks.py <in.cnf> <in.lrat> <def_name>", file=sys.stderr)
        sys.exit(1)
    cnf = parse_dimacs(sys.argv[1])
    total_steps, used_mask, blocks = convert_lrat_blocks(cnf, sys.argv[2])
    core_cnt = used_mask.bit_count()
    print(
        f"-- {sys.argv[3]}: {len(cnf)} clauses (core {core_cnt}), {total_steps} steps, {len(blocks)} blocks",
        file=sys.stderr,
    )
    print(format_lean_blocks(sys.argv[3], used_mask, blocks))
