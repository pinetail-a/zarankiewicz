# Zarankiewicz Numbers (`K_{3,3}`, `K_{4,4}`) — Frontier Search & Pure-Kernel Lean 4 Verification

極値組合せ論の未解決問題 **Zarankiewicz 数 $Z(m, n, s, t)$**（$K_{s,t}$-free な $m \times n$ 0-1 行列の最大 `1` 個数）に対する、**高速ビット並列探索（C++）＋ 独立全数検証 ＋ Lean 4 純粋カーネル形式証明（`native_decide` 不使用・標準 3 公理のみ）** パイプラインです。

- **Leaps in Bounds PR**: [daniel-munro/leaps-in-bounds#254](https://github.com/daniel-munro/leaps-in-bounds/pull/254)（新ファミリー `zarankiewicz-k33` / `zarankiewicz-k44` ＋ 検証済み witness 7 件）
- **対角線対称（$A = A^T$）進展詳細**: [`SYMMETRIC_PROGRESS.md`](SYMMETRIC_PROGRESS.md)

---

## 主な成果

### 1. 対角線対称（$A = A^T$）アプローチによる下界・上界の更新（2026-12-09）

Jason Davies 氏のリポジトリ（`jasondavies/zarankiewicz-numbers` commit `021ba59`）を参考に、対角線対称性（$A = A^T$）を軸に構造解析・対称探索・独立計算機証明を実施しました。

- **既知極値行列の対称化可能性（$n = 17 \dots 24$）**: [`scripts/sym_construct.py`](scripts/sym_construct.py)（Z3）により、Davies 氏の極値正方形 witness（`z17-k33/witness-138-six.txt` および $n=18 \dots 24$）はすべて行・列置換で対角線対称化可能（$z_{\mathrm{sym}}(n;3,3) = z(n,n;3,3)$）であることを確認しました（`z17-k33/witness-138.txt` は非対称化可能）。
- **対称シードからの非対称緩和・Z3 Exact-SAT LNS 検証**: [`scripts/z_asym_search.cpp`](scripts/z_asym_search.cpp) による一般空間での 10 スレッド局所緩和探索、および [`scripts/z_sat_lns.py`](scripts/z_sat_lns.py)（Z3 `QF_FD` による $k \in \{2,3,4\}$ 行/列一括 SAT 再構築＋等重み多様化ジャンプ、8 並列ワーカーで各 183〜365 回反復）をすべての主力ターゲット（$K_{4,4}\; n=14 \dots 18$, $K_{3,3}\; n=25, 26$）で実施しましたが、いずれも既存の対称解を超える重みは見つからず、得られた対称下界の堅牢性を確認しました。
- **独立計算機証明による新上界 $z(24,25;3,3) \le 249$**: 外部ライブラリ・nauty 一切不使用の純粋 C++20 プログラム [`scripts/prove_z24x25_ub.cpp`](scripts/prove_z24x25_ub.cpp) により、$z(24,24;3,3) = 240$ を前提として $z(24,25;3,3) \le 249$ を約 2.7 秒で全数証明しました（11 点上の 23 ブロック族で `min_load >= 9` が 0 件）。これにより [`scripts/analyze_z25_ub.py`](scripts/analyze_z25_ub.py) の削除連鎖から **$n=25 \dots 30$ の新上界**が確定しました。

#### A. $K_{3,3}$ 対角線新記録（Python 独立全数検証 `--symmetric` ＋ C++20 計算機証明）
| $(m, n)$ | 新下界 (LB・$A=A^T$) | 新上界 (UB) | 構成・証明手法 | Witness / 証明 |
| :---: | :---: | :---: | :--- | :--- |
| $24 \times 25$ | **243** (Lean 済) | **249**（従来 250） | 11 点 23 ブロック全数排除（C++20） | `scripts/prove_z24x25_ub.cpp` |
| $25 \times 25$ | **250**（従来 248） | **259**（従来 283） | 28×28 対称主小行列削除 / $\mathbb{Z}_5 \times \mathbb{Z}_5$ 10-正則 | `z_25_25_3_3_sym_250.txt` / `z_25_25_3_3_z5x5.txt` |
| $26 \times 26$ | **268**（従来 260） | **279**（従来 302） | 28×28 Hankel 対称主小行列削除 | `examples/zarankiewicz_witnesses/z_26_26_3_3_sym_268.txt` |
| $27 \times 27$ | **287**（対称版） | **300**（従来 320） | 28×28 Hankel 対称主小行列削除 | `examples/zarankiewicz_witnesses/z_27_27_3_3_sym_287.txt` |
| $28 \times 28$ | **308**（対称版） | **322**（従来 341） | 11-正則 Hankel 対称行列 | `examples/zarankiewicz_witnesses/z_28_28_3_3_sym_308.txt` |
| $29 \times 29$ | — | **344**（従来 362） | $z(24,25)\le 249$ からの削除連鎖 | `scripts/analyze_z25_ub.py` |
| $30 \times 30$ | **330**（対称版） | **367**（従来 381） | 11-正則 Hankel 対称行列 | `examples/zarankiewicz_witnesses/z_30_30_3_3_sym_330.txt` |

#### B. $K_{4,4}$ 対角線新記録（マルチスレッド対称 SA 探索・Python 独立全数検証 `--symmetric`）
| $(m, n)$ | 従来 LB | **新 LB（$A=A^T$）** | 構成手法 | Witness |
| :---: | :---: | :---: | :--- | :--- |
| $15 \times 15$ | 143 | **145** (+2) | 対称ビット並列 SA (`z_sym_search.cpp`) | `examples/zarankiewicz_witnesses/z_15_15_4_4_sym_145.txt` |
| $16 \times 16$ | 160 | **160** (対称版) | 10-正則 Hankel 対称行列 | `examples/zarankiewicz_witnesses/z_16_16_4_4_sym_160.txt` |
| $17 \times 17$ | 173 | **176** (+3) | 対称ビット並列 SA (`z_sym_search.cpp`) | `examples/zarankiewicz_witnesses/z_17_17_4_4_sym_176.txt` |
| $18 \times 18$ | 189 | **193** (+4) | 対称ビット並列 SA (`z_sym_search.cpp`) | `examples/zarankiewicz_witnesses/z_18_18_4_4_sym_193.txt` |

---

### 2. オープンフロンティアでの下界構成・Lean 4 形式検証（全 12 定理）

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

### 3. Lean 4 基盤定理（すべて外部依存ゼロ・標準 3 公理のみ）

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

# 6. 対角線対称 witness の独立全数検査（K_{s,t}-free かつ A = A^T）
python3 scripts/verify_z_witness.py --symmetric examples/zarankiewicz_witnesses/z_25_25_3_3_sym_250.txt 25 25 3 3
python3 scripts/verify_z_witness.py --symmetric examples/zarankiewicz_witnesses/z_26_26_3_3_sym_268.txt 26 26 3 3
python3 scripts/verify_z_witness.py --symmetric examples/zarankiewicz_witnesses/z_18_18_4_4_sym_193.txt 18 18 4 4

# 7. 対角線対称探索エンジン（C++20 マルチスレッド）
g++ -O3 -march=native -std=c++20 -pthread scripts/z_sym_search.cpp -o scripts/z_sym_search
./scripts/z_sym_search sym_abelian 5 5 1 3 3 10 11 10 10 101

# 8. z(24,25;3,3) <= 249 の完全独立計算機証明（C++20, 外部依存ゼロ）と上界連鎖解析
g++ -O3 -std=c++20 scripts/prove_z24x25_ub.cpp -o scripts/prove_z24x25_ub
./scripts/prove_z24x25_ub
python3 scripts/analyze_z25_ub.py

# 9. Z3 Exact-SAT LNS（k=2,3,4 行/列一括 SAT 再構築）
python3 scripts/z_sat_lns.py 17 4 4 65 8 out.txt examples/zarankiewicz_witnesses/z_17_17_4_4_sym_176.txt 2,3,4
```
