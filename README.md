# Zarankiewicz Numbers (`K_{3,3}`, `K_{4,4}`) — Frontier Search & Pure-Kernel Lean 4 Verification

極値組合せ論の未解決問題 **Zarankiewicz 数 $Z(m, n, s, t)$**（$K_{s,t}$-free な $m \times n$ 0-1 行列の最大 `1` 個数）に対する、**高速ビット並列探索（C++）＋ 独立全数検証 ＋ Lean 4 純粋カーネル形式証明（`native_decide` 不使用・標準 3 公理のみ）** パイプラインです。

- **Leaps in Bounds PR**: [daniel-munro/leaps-in-bounds#254](https://github.com/daniel-munro/leaps-in-bounds/pull/254)（新ファミリー `zarankiewicz-k33` / `zarankiewicz-k44` ＋ 検証済み witness 7 件）

---

## 主な成果

### 1. オープンフロンティアでの下界構成・Lean 4 形式検証（全 12 定理）

すべての witness 行列は `scripts/z_search.cpp` で探索し、独立した Python 全数検査スクリプト（`scripts/verify_z_witness.py`）で検証した上で、[`ZarankiewiczStep1/ZarankiewiczFrontierProofs.lean`](ZarankiewiczStep1/ZarankiewiczFrontierProofs.lean) にて **`native_decide` なし（`rfl` のみ）・標準 3 公理 `[propext, Classical.choice, Quot.sound]` のみ**で形式証明しています。

#### A. $K_{3,3}$ フロンティア（対角線既知厳密値は $24 \times 24 = 240$ まで）
| $(m, n)$ | 検証済み下界 (LB) | 理論上界 (UB) | 構成手法 | Witness |
| :---: | :---: | :---: | :--- | :--- |
| $24 \times 24$ | **240**（既知厳密値） | 240 | 巡回行列（Davies 2026） | `examples/zarankiewicz_witnesses/z_24_24_3_3_cyc.txt` |
| $24 \times 25$ | **243** | 250 (削除法) | $24 \times 24$ 巡回 + 貪欲列拡張 | `examples/zarankiewicz_witnesses/z_24_25_3_3.txt` |
| $25 \times 25$ | **248** | 260 (削除法) / 283 (Roman) | $24 \times 25$ + 貪欲行拡張 | `examples/zarankiewicz_witnesses/z_25_25_3_3.txt` |
| $25 \times 26$ | **250** | 291 (Roman) | $26 \times 26$ 巡回から 1 行削除 | `examples/zarankiewicz_witnesses/z_25_26_3_3.txt` |
| $26 \times 26$ | **260** | 302 (Roman) | 10-正則巡回行列 | `examples/zarankiewicz_witnesses/z_26_26_3_3_cyc.txt` |

#### B. $K_{4,4}$ フロンティア（OEIS `A006616` は $13 \times 13 = 117$ までで終了）
| $(m, n)$ | 検証済み下界 (LB) | 理論上界 (UB) | 構成手法 | Witness |
| :---: | :---: | :---: | :--- | :--- |
| $13 \times 13$ | **117**（厳密値再現） | 117 | ビット並列 SA（0.26s） | `examples/zarankiewicz_witnesses/z_13_13_4_4.txt` |
| $13 \times 14$ | **122** | 126 (削除法) | ビット並列 SA | `examples/zarankiewicz_witnesses/z_13_14_4_4.txt` |
| $14 \times 14$ | **129** | 135 (削除法) / 140 (Roman) | ビット並列 SA | `examples/zarankiewicz_witnesses/z_14_14_4_4.txt` |
| $14 \times 15$ | **135** | 148 (Roman) | シード付き SA | `examples/zarankiewicz_witnesses/z_14_15_4_4.txt` |
| $15 \times 15$ | **143** | 157 (Roman) | ビット並列 SA | `examples/zarankiewicz_witnesses/z_15_15_4_4.txt` |
| $15 \times 16$ | **150** | 166 (Roman) | $16 \times 16$ 巡回から 1 行削除 | `examples/zarankiewicz_witnesses/z_15_16_4_4.txt` |
| $16 \times 16$ | **160** | 177 (Roman) | 10-正則巡回行列 | `examples/zarankiewicz_witnesses/z_16_16_4_4_cyc.txt` |

### 2. Lean 4 基盤定理（すべて外部依存ゼロ・標準 3 公理のみ）

- **[`ZarankiewiczStep1/ZarankiewiczDoubleLex.lean`](ZarankiewiczStep1/ZarankiewiczDoubleLex.lean)**:
  - Double-Lex 対称性破壊 WLOG 定理（`exists_doubleLex_preserving`）：任意の $K_{s,t}$-free 行列は、行・列ともに辞書順非増加に整列された $K_{s,t}$-free 行列に変換可能。
- **[`ZarankiewiczStep1/ZarankiewiczWitness.lean`](ZarankiewiczStep1/ZarankiewiczWitness.lean)**:
  - Brian Kernighan の `x &&& (x - 1)` による高速ビットマスクチェッカー（`checkK3Witness` / `checkK4Witness`）とその健全性定理。
  - 行削除・列削除によるダブルカウンティング上界定理（`upperBound_row_deletion` / `upperBound_col_deletion`）。
- **[`ZarankiewiczStep1/ZarankiewiczRoman.lean`](ZarankiewiczStep1/ZarankiewiczRoman.lean)**:
  - Roman (1975) の凸性上界定理（`upperBound_roman`）の完全形式化、およびオープンセル（$25 \times 25 \le 283$, $26 \times 26 \le 302$, $14 \times 14 \le 140$, $15 \times 15 \le 157$, $16 \times 16 \le 177$）の上界証明。
- **[`ZarankiewiczStep1/KernelRUP.lean`](ZarankiewiczStep1/KernelRUP.lean) / [`BookRamseySAT.lean`](ZarankiewiczStep1/BookRamseySAT.lean) / [`BookRamseyProofs.lean`](ZarankiewiczStep1/BookRamseyProofs.lean)**:
  - 外部依存なしの純粋カーネル Bitmask RUP チェッカーおよび Book Ramsey 対称性破壊上界証明（$R(B_1,B_1)\le 6, R(B_1,B_2)\le 7, R(B_2,B_2)\le 10, R(B_2,B_3)\le 11$）。
- **[`ZarankiewiczStep1/Basic.lean`](ZarankiewiczStep1/Basic.lean) / [`Proofs.lean`](ZarankiewiczStep1/Proofs.lean)**:
  - Step 1 ベースライン：$Z(4, 4, 3, 3) = 13$ の純粋カーネル証明。

---

## 再現方法

```bash
# 1. Lean 4 全モジュールのビルド＆公理チェック
lake build

# 2. LP / 削除法上界の一覧表示
python3 scripts/zarankiewicz_lp.py

# 3. C++ ビット並列探索エンジンのコンパイル＆実行例
g++ -O3 -march=native -std=c++20 scripts/z_search.cpp -o scripts/z_search
./scripts/z_search 14 14 4 4 128 30 42 examples/zarankiewicz_witnesses/z_14_14_4_4.txt sa

# 4. 独立 Python 全数検査ベリファイア
python3 scripts/verify_z_witness.py examples/zarankiewicz_witnesses/z_26_26_3_3_cyc.txt 26 26 3 3

# 5. Witness から Lean 4 証明ファイルを再生成
python3 scripts/export_lean_witnesses.py
```
