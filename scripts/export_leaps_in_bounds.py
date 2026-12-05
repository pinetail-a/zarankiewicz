#!/usr/bin/env python3
"""
Export the dependency-free KernelRUP + BookRamseySAT + BookRamseyProofs + Bridge
into `leaps-in-bounds-export/` following the exact directory layout and module
naming of `daniel-munro/leaps-in-bounds`.
"""
import datetime
import os
import shutil

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "leaps-in-bounds-export")
PROOFS_DIR = os.path.join(OUT, "formal", "LeapsInBounds", "Proofs", "BookRamseySAT")
CERTS_DIR = os.path.join(OUT, "certificates", "book-ramsey")


def rewrite_imports(src_path: str, dst_path: str):
    with open(src_path) as f:
        text = f.read()
    text = text.replace(
        "import ZarankiewiczStep1.KernelRUP",
        "import LeapsInBounds.Proofs.BookRamseySAT.KernelRUP",
    )
    text = text.replace(
        "import ZarankiewiczStep1.BookRamseySAT",
        "import LeapsInBounds.Proofs.BookRamseySAT.BookRamseySAT",
    )
    with open(dst_path, "w") as f:
        f.write(text)


def main():
    os.makedirs(PROOFS_DIR, exist_ok=True)
    os.makedirs(CERTS_DIR, exist_ok=True)

    for name in ["KernelRUP.lean", "BookRamseySAT.lean", "BookRamseyProofs.lean"]:
        rewrite_imports(
            os.path.join(ROOT, "ZarankiewiczStep1", name),
            os.path.join(PROOFS_DIR, name),
        )
    shutil.copyfile(
        os.path.join(OUT, "Bridge.lean"),
        os.path.join(PROOFS_DIR, "Bridge.lean"),
    )

    today = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d")
    specs = [
        (1, 1, 6, 1),
        (1, 2, 7, 2),
        (2, 2, 10, 3),
        (2, 3, 11, 4),
    ]
    for m, n, N, plen in specs:
        cert_id = f"book-ramsey-{m}-{n}-upper-{N}"
        yml = f"""constant: book-ramsey-{m}-{n}
bound: upper
value: {N}
kind: lean
lean:
  module: LeapsInBounds.Proofs.BookRamseySAT.Bridge
  theorem: LeapsInBounds.Proofs.BookRamseySAT.book_ramsey_{m}_{n}_upper
submitted_by: pinetail-a
date: {today}
notes: >-
  Verified in the Lean 4 kernel (no native_decide) via a dependency-free bitmask
  RUP certificate checker (KernelRUP) and verified prefix lex-leader symmetry
  breaking (plen={plen}) from a CaDiCaL --stabilizeonly LRAT refutation, built
  with Antigravity.
"""
        with open(os.path.join(CERTS_DIR, f"{cert_id}.yml"), "w") as f:
            f.write(yml)

    print(f"Exported Leaps in Bounds proof package and {len(specs)} certificates to {OUT}")


if __name__ == "__main__":
    main()
