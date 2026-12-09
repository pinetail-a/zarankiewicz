# Zarankiewicz 数 $z(n,n; s,t)$ に対する対角線対称（$A = A^T$）アプローチの進捗報告

Jason Davies 氏の研究リポジトリ（`jasondavies/zarankiewicz-numbers` commit `021ba59`）により $z(n,n;3,3)$ は $n=24$（$z(24,24;3,3) = 240$）まで厳密確定しています。本研究では **対角線対称性（$A = A^T$）** を軸に、既知極値行列の構造解析、対称探索による下界更新、および完全独立 C++20 計算機証明による上界更新を実施しました。

---

## 1. 構造解析：Davies 極値行列（$n=17 \dots 24$）はすべて対称化可能

`scripts/sym_construct.py`（Z3 ソルバー使用）により、Jason Davies の公開 witness 行列 $n=17 \dots 24$ に対して独立な行・列置換で $A = A^T$ とできるか（$M P_\alpha$ が対称となる列置換 $\alpha$ の存在）を検証しました。

| サイズ | 重み | Witness | 対称化可能性 |
| :---: | :---: | :--- | :--- |
| $17\times 17$ | 138 | `z17-k33/witness-138.txt` | **不可**（行・列次数分布は一致するが UNSAT） |
| $17\times 17$ | 138 | `z17-k33/witness-138-six.txt` | **可能** |
| $18\times 18$ | 150 | `z18-k33/witness-150.txt` | **可能** |
| $19\times 19$ | 164 | `z19-k33/witness-164.txt` | **可能** |
| $20\times 20$ | 180 | `z20-k33/witness-180.txt` | **可能** |
| $21\times 21$ | 193 | `z21-k33/witness-193.txt` | **可能** |
| $22\times 22$ | 210 | `z22-k33/witness-210.txt`（一意） | **可能** |
| $23\times 23$ | 225 | `z23-k33/witness-225.txt` | **可能** |
| $24\times 24$ | 240 | `z24-k33/witness-240.txt` | **可能** |

これにより、少なくとも $17 \le n \le 24$ の範囲では対角線対称制限下での最大値 $z_{\mathrm{sym}}(n; 3,3)$ が一般の $z(n,n;3,3)$ と一致（$z_{\mathrm{sym}}(n;3,3) = z(n,n;3,3)$）することが確認されました。

---

## 2. 下界（Lower Bounds）の新記録（すべて $A = A^T$ かつ独立全数検証済）

### A. $K_{3,3}$ 対角線（$z(n,n;3,3)$）
28×28 巡回行列（重み 308）の Hankel 対称化 $A_{ij} = \mathbf{1}[(i+j)\bmod 28 \in S]$ と対称主小行列削除（`scripts/sym_construct.py`）、および有限アーベル群 Cayley 和行列探索（`scripts/z_sym_search.cpp` `sym_abelian`）により以下を達成しました：

| サイズ | 従来 LB（2026-12-08） | **新 LB（対称）** | 増分 | 構成手法 | Witness ファイル |
| :---: | :---: | :---: | :---: | :--- | :--- |
| $25\times 25$ | 248 | **250** | **+2** | 28×28 対称主小行列削除（$I=\{0,1,4\}$） | `examples/zarankiewicz_witnesses/z_25_25_3_3_sym_250.txt` |
| $25\times 25$ | 248 | **250** | **+2** | $\mathbb{Z}_5 \times \mathbb{Z}_5$ 上の 10-正則対称 Cayley 和行列 | `examples/zarankiewicz_witnesses/z_25_25_3_3_z5x5.txt` |
| $26\times 26$ | 260 | **268** | **+8** | 28×28 対称主小行列削除（$I=\{0,1\}$） | `examples/zarankiewicz_witnesses/z_26_26_3_3_sym_268.txt` |
| $27\times 27$ | 287 | **287** (対称版) | 0 | 28×28 対称主小行列削除（$I=\{0\}$） | `examples/zarankiewicz_witnesses/z_27_27_3_3_sym_287.txt` |
| $28\times 28$ | 308 | **308** (対称版) | 0 | 11-正則 Hankel 対称行列 | `examples/zarankiewicz_witnesses/z_28_28_3_3_sym_308.txt` |
| $30\times 30$ | 330 | **330** (対称版) | 0 | 11-正則 Hankel 対称行列 | `examples/zarankiewicz_witnesses/z_30_30_3_3_sym_330.txt` |

### B. $K_{4,4}$ 対角線（$z(n,n;4,4)$）
マルチスレッド対称ビット並列 SA 探索（`scripts/z_sym_search.cpp` `sym_pen` / `sym_sa`）により、$n=15, 17, 18$ で世界記録を更新しました：

| サイズ | 従来 LB（2026-12-08） | **新 LB（対称）** | 増分 | 構成手法 | Witness ファイル |
| :---: | :---: | :---: | :---: | :--- | :--- |
| $15\times 15$ | 143 | **145** | **+2** | 対称 SA（`sym_pen` $\to$ `sym_sa`） | `examples/zarankiewicz_witnesses/z_15_15_4_4_sym_145.txt` |
| $16\times 16$ | 160 | **160** (対称版) | 0 | 10-正則 Hankel 対称行列 | `examples/zarankiewicz_witnesses/z_16_16_4_4_sym_160.txt` |
| $17\times 17$ | 173 | **176** | **+3** | 対称 SA（`sym_pen` $\to$ `sym_sa`） | `examples/zarankiewicz_witnesses/z_17_17_4_4_sym_176.txt` |
| $18\times 18$ | 189 | **193** | **+4** | 対称 SA（`sym_pen` $\to$ `sym_sa`） | `examples/zarankiewicz_witnesses/z_18_18_4_4_sym_193.txt` |

---

## 3. 上界（Upper Bounds）の進捗：完全独立計算機証明 $z(24,25;3,3) \le 249$

`scripts/prove_z24x25_ub.cpp`（外部ライブラリ・nauty 一切不使用の純粋 C++20 プログラム）により、$z(24,24;3,3)=240$ を前提として **$z(24,25;3,3) \le 249$** を 2.4 秒で完全証明しました。

### 証明の骨子
1. 重み 250 の $K_{3,3}$-free $24\times 25$ 行列が存在すると仮定すると、各列削除から全列次数 $\ge 250 - 240 = 10$、総和 250 より全列次数がちょうど 10 となる。
2. 平均行次数 $250/24 > 10$ より次数 $\ge 11$ の行が存在し、その 11 列の支持集合 $P$ への残り 23 行の射影は、サイズ $\le 5$（$10s \le 2s + 44 \implies s \le 5$）、互いに交わり $\le 2$、各点の load $= 9$（総和 99）の 23 ブロック族を与える。
3. 5-ブロック数 $m \ge 7$、4-ブロック数 $n_4 \ge 30 - 2m$ が必要となる。`prove_z24x25_ub.cpp` は individualization-refinement による完全正規形で $m \ge 7$ の同型類 **21 個**（Davies 2026 と完全一致）を全列挙し、各族に両立するサイズ $30-2m$ の 4-ブロッククリーク全 **18 解**（すべて $m=7$）の最小点 load が `7:5, 8:13` で **9 に達するものが 0 件**であることを確認しました（正の対照：$\text{min\_load} \ge 8$ は 13 解存在）。

### 削除連鎖による $n=25 \dots 30$ への新上界（`scripts/analyze_z25_ub.py`）

| サイズ | Roman (1975) | 従来 UB (`leaps-in-bounds`) | 単純削除 ($24\times 25 \le 250$) | **新 UB ($24\times 25 \le 249$)** | 改善幅 |
| :---: | :---: | :---: | :---: | :---: | :--- |
| $24\times 25$ | 273 | — | 250 | **249** | -1 (vs 単純削除) |
| $25\times 25$ | 283 | 283 | 260 | **259** | **-24** (vs 従来) / -1 (vs 単純) |
| $26\times 26$ | 302 | 302 | 280 | **279** | **-23** (vs 従来) / -1 (vs 単純) |
| $27\times 27$ | 322 | 320 | 301 | **300** | **-20** (vs 従来) / -1 (vs 単純) |
| $28\times 28$ | 341 | 341 | 323 | **322** | **-19** (vs 従来) / -1 (vs 単純) |
| $29\times 29$ | 362 | 362 | 345 | **344** | **-18** (vs 従来) / -1 (vs 単純) |
| $30\times 30$ | 383 | 381 | 368 | **367** | **-14** (vs 従来) / -1 (vs 単純) |

また、`scripts/analyze_z25_ub.py` により、$25\times 25$ 重み 259 では全行・全列次数 $\ge 10$ かつ $s \le 5$（**6-block 不在**）、さらに総和上限から全次数が $\{10, 11, 12, 13\}$ に制限されることまで確認しました。

---

## 4. 対称シードからの非対称緩和実験（Symmetry-Breaking Relaxation）

対角線対称制約（$A = A^T$）で得た最良 witness をシードとして、対称制約を完全に外した一般空間（$n^2$ 自由度・1ビット反転）でマルチスレッド局所探索（`scripts/z_asym_search.cpp`：`asym_pen`＋`asym_sa`、10スレッド）を実行し、さらなる重み増加が可能かを検証しました。

| パラメータ | シード（重み） | 目標重み | 探索時間 | 結果 | 最良残余違反数 $E$ |
| :---: | :--- | :---: | :---: | :--- | :---: |
| $K_{3,3}\; 25\times 25$ | `z_25_25_3_3_sym_250.txt` (250) | 251 | 30s+25s | 更新なし (250) | 9（対称時 14） |
| $K_{3,3}\; 25\times 25$ | `z_25_25_3_3_z5x5.txt` (250) | 251 | 30s+25s | 更新なし (250) | 20 |
| $K_{3,3}\; 26\times 26$ | `z_26_26_3_3_sym_268.txt` (268) | 269 | 30s+25s | 更新なし (268) | 11（対称時 14） |
| $K_{3,3}\; 27\times 27$ | `z_27_27_3_3_sym_287.txt` (287) | 288+ | 25s | 更新なし (287) | — |
| $K_{3,3}\; 28\times 28$ | `z_28_28_3_3_sym_308.txt` (308) | 309+ | 25s | 更新なし (308) | — |
| $K_{3,3}\; 30\times 30$ | `z_30_30_3_3_sym_330.txt` (330) | 331+ | 25s | 更新なし (330) | — |
| $K_{4,4}\; 14\times 14$ | `z_14_14_4_4.txt` (129) | 130 | 20s+20s | 更新なし (129) | 2 |
| $K_{4,4}\; 15\times 15$ | `z_15_15_4_4_sym_145.txt` (145) | 146 | 25s+25s | 更新なし (145) | 10（対称時 6） |
| $K_{4,4}\; 16\times 16$ | `z_16_16_4_4_sym_160.txt` (160) | 161 | 25s+25s | 更新なし (160) | 7（対称時 4） |
| $K_{4,4}\; 17\times 17$ | `z_17_17_4_4_sym_176.txt` (176) | 177 | 25s+25s | 更新なし (176) | 2（対称時 4） |
| $K_{4,4}\; 18\times 18$ | `z_18_18_4_4_sym_193.txt` (193) | 194 | 30s+25s | 更新なし (193) | 4（対称時 4） |

**知見**: 対角線対称空間で発見した高密度構造は、対称制約を外した一般の $n\times n$ 空間内でも非常に深い局所最適（剛直な basin）を形成しており、短時間の局所緩和では +1 を絞り出すには至りませんでした（特に $K_{3,3}\; 25\times 25$ の $\mathbb{Z}_5 \times \mathbb{Z}_5$ 解では 251 で残余違反 20）。

---

## 5. Z3 Exact-SAT LNS による多行・多列一括厳密再構築実験

1 セル反転の局所最適を超えるため、Z3 5.1.0 の有限領域 SAT バックエンド（`QF_FD`）を用いた Exact-SAT Large Neighborhood Search（[`scripts/z_sat_lns.py`](scripts/z_sat_lns.py)）を構築しました。固定行の包含極大共通部分マスクを前計算した上で、$k \in \{2, 3, 4\}$ 行（および転置により $k$ 列）を同時に自由変数として厳密 SAT 再構築し、等重みでのハミング距離多様化ジャンプと $+1$ 探索を 8 並列ワーカーで反復しました。

| パラメータ | シード（重み） | $k$ / 時間 | 探索統計（8ワーカー合計） | 結果（`best_LB`） |
| :---: | :--- | :---: | :--- | :---: |
| $K_{4,4}\; 14\times 14$ | `z_14_14_4_4.txt` (129) | `2,3,4` / 60s | `iters=365, +1_sat=16, div_sat=312, unsat=286, unk=63` | 129（更新なし） |
| $K_{4,4}\; 15\times 15$ | `z_15_15_4_4_sym_145.txt` (145) | `2,3,4` / 45s | `iters=283, +1_sat=10, div_sat=250, unsat=237, unk=36` | 145（更新なし） |
| $K_{4,4}\; 16\times 16$ | `z_16_16_4_4_sym_160.txt` (160) | `2,3,4` / 45s | `iters=277, +1_sat=8, div_sat=237, unsat=234, unk=35` | 160（更新なし） |
| $K_{4,4}\; 17\times 17$ | `z_17_17_4_4_sym_176.txt` (176) | `2,3,4` / 65s | `iters=259, +1_sat=7, div_sat=197, unsat=181, unk=71` | 176（更新なし） |
| $K_{4,4}\; 18\times 18$ | `z_18_18_4_4_sym_193.txt` (193) | `2,3,4` / 60s | `iters=183, +1_sat=1, div_sat=119, unsat=112, unk=70` | 193（更新なし） |
| $K_{3,3}\; 25\times 25$ | `z_25_25_3_3_sym_250.txt` (250) | `2,3` / 45s | `iters=223, +1_sat=7, div_sat=193, unsat=163, unk=53` | 250（更新なし） |
| $K_{3,3}\; 25\times 25$ | `z_25_25_3_3_z5x5.txt` (250) | `2,3` / 40s | `iters=205, +1_sat=5, div_sat=175, unsat=161, unk=39` | 250（更新なし） |
| $K_{3,3}\; 26\times 26$ | `z_26_26_3_3_sym_268.txt` (268) | `2,3` / 45s | `iters=217, +1_sat=7, div_sat=186, unsat=161, unk=49` | 268（更新なし） |

（※ `+1_sat` は停滞時に 1 点緩和した後の回復分を含む）
**知見**: 183〜365 回の $k$ 行/列一括 SAT 再構築および数百回の等重み多様化ジャンプをもってしても、対角線対称探索・構成で得た現在値を超える構成は得られませんでした。これは、今回見つけた対称下界（$25\times 25 \ge 250$, $26\times 26 \ge 268$, $K_{4,4}\; 15\times 15 \ge 145$, $17\times 17 \ge 176$, $18\times 18 \ge 193$）が 2〜4 行/列近傍でも極めて堅牢な局所最適（あるいは大域最適に非常に近い水準）に位置していることを示しています。

---

## 6. 再現・独立検証コマンド

```powershell
# Witness の独立全数検査（K_{s,t}-free かつ A = A^T）
python scripts/verify_z_witness.py --symmetric examples/zarankiewicz_witnesses/z_25_25_3_3_sym_250.txt 25 25 3 3
python scripts/verify_z_witness.py --symmetric examples/zarankiewicz_witnesses/z_25_25_3_3_z5x5.txt 25 25 3 3
python scripts/verify_z_witness.py --symmetric examples/zarankiewicz_witnesses/z_26_26_3_3_sym_268.txt 26 26 3 3
python scripts/verify_z_witness.py --symmetric examples/zarankiewicz_witnesses/z_15_15_4_4_sym_145.txt 15 15 4 4
python scripts/verify_z_witness.py --symmetric examples/zarankiewicz_witnesses/z_17_17_4_4_sym_176.txt 17 17 4 4
python scripts/verify_z_witness.py --symmetric examples/zarankiewicz_witnesses/z_18_18_4_4_sym_193.txt 18 18 4 4

# z(24,25;3,3) <= 249 の完全独立計算機証明（C++20, 外部依存ゼロ）
g++ -O3 -std=c++20 scripts/prove_z24x25_ub.cpp -o scripts/prove_z24x25_ub.exe
.\scripts\prove_z24x25_ub.exe

# 上界連鎖表および 25x25 重み 259 の Z3 LP 解析
python scripts/analyze_z25_ub.py

# 非対称緩和探索（対称シードからの一般空間 10-スレッド探索）
g++ -O3 -std=c++20 -pthread scripts/z_asym_search.cpp -o scripts/z_asym_search.exe
.\scripts\z_asym_search.exe asym_sa 17 4 4 25 10 7008 out.txt examples/zarankiewicz_witnesses/z_17_17_4_4_sym_176.txt

# Z3 Exact-SAT LNS（k=2,3,4 行/列一括 SAT 再構築＋多様化ウォーク）
python scripts/z_sat_lns.py 17 4 4 65 8 out.txt examples/zarankiewicz_witnesses/z_17_17_4_4_sym_176.txt 2,3,4
```
