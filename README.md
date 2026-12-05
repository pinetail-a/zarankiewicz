# Lean 4 × SAT (Kernel RUP / LRAT) Combinatorics Pipeline (`Leaps in Bounds` 対応版)

外部 SAT ソルバー（CaDiCaL）の UNSAT 証明書と **対称性破壊（Prefix Lex-Leader）** を組み合わせ、**[Leaps in Bounds](https://leapsinbounds.org)** の厳格な検証基準（**`native_decide` 禁止・外部ライブラリ依存なし・標準3公理のみ・500 KB 以内・カーネル再検証パス**）に完全準拠した Lean 4 エンドツーエンド形式証明パイプラインです。

---

## 特徴（Leaps in Bounds 準拠設計）

1. **`native_decide` ゼロ（純粋カーネル検証）**
   - すべての定理が `[propext, Classical.choice, Quot.sound]` の3標準公理のみに依存し、`Leaps in Bounds` の `scripts/check_lean.lean`（`Kernel.Environment.replay` + 公理監査）をそのまま通過します。
2. **外部依存ゼロの高速 Bitmask RUP チェッカー (`ZarankiewiczStep1/KernelRUP.lean`)**
   - Lean 4 コア（`Init`）のみで実装されているため、`daniel-munro/leaps-in-bounds` の `formal/LeapsInBounds/Proofs/` にそのままコピーしてビルドできます。
   - 節を GMP 多倍長整数のビットマスク対 `(pos, neg : Nat)` として表現し、圧縮二分トライ（`ClauseTrie`）＋ UNSAT コア抽出フィルタ（`usedMask`）＋ 64ステップ分割＋スパイン強制評価（`forceTrie`）により、デフォルトの `maxRecDepth` のままカーネル内で高速検証します。
3. **形式検証済み Prefix Lex-Leader 対称性破壊 (`ZarankiewiczStep1/BookRamseySAT.lean`)**
   - 隣接頂点互換 `swapAdj i` に対する上部の帯領域 `plen × N` の二進ポテンシャル最大化により、任意の極値反例グラフが `IsLexLeader N plen` を満たす同型グラフへ変換可能であることを Lean 4 で形式証明。
   - 補助変数ゼロで対称性破壊節を生成し、例えば $R(B_2, B_3) \le 11$ の CaDiCaL (`--stabilizeonly`) 証明ステップ数を数千ステップから **320 ステップ（UNSAT コア 632 節、証明サイズ約 20 KB）** まで圧縮しています。

---

## 検証済みターゲット一覧

### 1. Book Ramsey Numbers（`Leaps in Bounds` 公式ファミリー `book-ramsey`・現在サイト上で Unverified の上界 4 件）
`leaps-in-bounds-export/` に、`daniel-munro/leaps-in-bounds` へそのまま PR 提出できるモジュール一式と YAML 証明書を出力します：

| Constant ID | 定理 | 状態（Leaps in Bounds） | 対称性破壊 `plen` | UNSAT コア / 全節数 | RUP ステップ数 |
| :--- | :--- | :--- | :---: | :---: | :---: |
| `book-ramsey-1-1` | $R(B_1, B_1) \le 6$ | Unverified → **Verified Ready** | 1 | 18 / 124 | 7 |
| `book-ramsey-1-2` | $R(B_1, B_2) \le 7$ | Unverified → **Verified Ready** | 2 | 34 / 328 | 10 |
| `book-ramsey-2-2` | $R(B_2, B_2) \le 10$ | Unverified → **Verified Ready** | 3 | 94 / 2,566 | 39 |
| `book-ramsey-2-3` | $R(B_2, B_3) \le 11$ | Unverified → **Verified Ready** | 4 | 632 / 6,701 | 320 |

### 2. Zarankiewicz Numbers（Step 1 ベースライン・カーネル検証化済み）
- `ZarankiewiczStep1/Basic.lean`, `ZarankiewiczStep1/Proofs.lean`:
  - $Z(4, 4, 3, 3) = 13$ の上界（`lrat_reflect_cnf +kernel`）および下界（`decide`）を、`native_decide` なしの標準3公理のみで証明済み。

---

## 使い方

### Book Ramsey パイプライン（CNF生成 → CaDiCaL → Lean カーネル検証 → Leaps in Bounds パッケージ出力）
```bash
bash scripts/run_leaps_in_bounds.sh
```

### Zarankiewicz Step 1 パイプライン
```bash
bash scripts/run_step1.sh
```

### `daniel-munro/leaps-in-bounds` クローンでのローカル検証手順
```bash
cp -r leaps-in-bounds-export/formal/LeapsInBounds/Proofs/BookRamseySAT /path/to/leaps-in-bounds/formal/LeapsInBounds/Proofs/
cp leaps-in-bounds-export/certificates/book-ramsey/*.yml /path/to/leaps-in-bounds/certificates/book-ramsey/

cd /path/to/leaps-in-bounds
python scripts/check_certificates.py --allow-pending \
  --new certificates/book-ramsey/book-ramsey-1-1-upper-6.yml \
  --new certificates/book-ramsey/book-ramsey-1-2-upper-7.yml \
  --new certificates/book-ramsey/book-ramsey-2-2-upper-10.yml \
  --new certificates/book-ramsey/book-ramsey-2-3-upper-11.yml
python scripts/verify_certificates.py --dry-run -v \
  book-ramsey-1-1-upper-6 book-ramsey-1-2-upper-7 book-ramsey-2-2-upper-10 book-ramsey-2-3-upper-11
```
