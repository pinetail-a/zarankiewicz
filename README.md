# Zarankiewicz Step 1: Lean 4 × SAT (LRAT) 最小パイプライン

Zarankiewicz 数 $Z(4, 4, 3, 3) = 13$ を題材に、Lean 4 と外部 SAT ソルバー（CaDiCaL + `lrat-catcher`）を連携させたエンドツーエンドの形式証明パイプラインを構築したプロジェクトです。

## 構成

- `ZarankiewiczStep1/Basic.lean`:
  - `hasBiclique`, `edgeCount`, `IsZarankiewiczWitness`, `zarankiewiczUpper`, `zarankiewiczNumber` の定義
  - 補助変数なし CNF エンコーディング `encodeZarankiewiczUpper` と健全性証明 `upper_of_unsat`
  - 下界検証チェッカー `checkZarankiewiczWitness` と正当性証明 `checkZarankiewiczWitness_spec`
- `Gen.lean` (`z-gen`):
  - Lean 内の `encodeZarankiewiczUpper` 関数そのものから DIMACS `.cnf` ファイルを生成（ラウンドトリップ検証付き）
- `ZarankiewiczStep1/Proofs.lean`:
  - CaDiCaL の LRAT 証明書 (`examples/z_4_4_3_3_14.lrat`) を `lrat_reflect_cnf` で取り込み上界 $Z(4,4,3,3) \le 13$ を証明
  - 具体的な $4 \times 4$ 行列 `witness_4_4_3_3` を `native_decide` で検証し下界 $Z(4,4,3,3) \ge 13$ を証明
  - 両者を結合した定理 `Z_4_4_3_3 : zarankiewiczNumber 4 4 3 3 13` を確立
- `scripts/run_step1.sh`:
  - CNF 生成 → CaDiCaL 実行 → Lean 4 ビルド・検証を一括実行するスクリプト

## 実行方法

```bash
bash scripts/run_step1.sh
```
