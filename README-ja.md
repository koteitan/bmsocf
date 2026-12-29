[← Back](https://github.com/koteitan/bmsocf) | [Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# BMS に着想を得た有限反映による $`\lvert Z_2\rvert`$ の順序数崩壊関数

次の等式を Lean で証明した。ここで FR は有限反映 (finite reflection) を表す。

```math
\lvert Z_2\rvert
= \psi_{\mathrm{FR}}(J_\omega)
= \sup_{h \lt \omega} \psi_{\mathrm{FR}}(J_h).
```

$`J_h`$ は $`h`$ 層の有限図式を反映させる木の根である。木を作るときに Bashicu Matrix System（BMS）の行列や展開規則は使わない。木の各点に可算順序数を自由に書き込んで大きな整列順序を作る。その順序を、書き込んだ値を参照しながら可算順序数に崩す。

## 各章

1. [有限反映と崩壊関数の定義](ja/01-def.md) — 有限反映、語の順序、有限項による表記
2. [上界](ja/02-upper.md) — 項の符号化と二階算術での最小元原理の証明
3. [下界](ja/03-lower.md) — 有限図式のランクによる BM4 の位置の評価
4. [BMS と BMSOCF の対応例](ja/04-example.md) — SRO までの拡張 Buchholz の ψ との対応と、SRO を超える 7 例
5. [添字付きの崩壊関数](ja/05-indexed.md) — 最小の非可算順序数の表し方と、異なる添字を組み合わせた計算

**主定理**　[Upper.lean](Upper.lean) の `FR.upper` が上界、[FiniteReflection.lean](FiniteReflection.lean) の `FR.lower` が下界である。両者を合わせた `FR.equality` が最初の等号を、`FR.limit` が右の等号を与える。

ここでの $`\lvert Z_2\rvert`$ は [Z2BM4.Presentation と z2Ordinal](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Comparison.lean) に従う。自然数上の再帰的な線形順序で、比較が算術式で与えられ、最小元原理に二階算術の Hilbert 証明があるものの順序型の上限である。下界には同プロジェクトの [z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Equality.lean) を使う。

## 再検査

[apgoucher/z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0) のリンク先のリビジョンを隣の `z2_eq_bm4` ディレクトリに置き、同プロジェクトをビルドしておく。検査には同プロジェクトの Lean 4.33.0-rc1 と Mathlib を使った。このリポジトリのルートから次を実行する。

```sh
leanman build -C .
```

## 参考文献

### 論文

- Anton Freund, [Π¹₁-Comprehension as a Well-Ordering Principle](https://arxiv.org/pdf/1809.06759v3#page=2), *Advances in Mathematics* **355** (2019), 106767 — 定義 1.2 の Bachmann–Howard 型の崩壊条件と、6–7 ページの最小閉包の構成を用いた。
- Rachel Hunter, [Well-Orderedness of the Bashicu Matrix System](https://arxiv.org/pdf/2307.04606v3), arXiv:2307.04606v3 (2024) — 定義 1.1 が行列と展開規則を与え、定理 2.7 が BMS の整礎性を示す。
- DH, 「Bashicu Matrix System ver. 4 の停止性と展開関係の整礎性」, 巨大数研究 Wiki (2026). [論文 PDF](https://googology.fandom.com/ja/wiki/%E3%83%95%E3%82%A1%E3%82%A4%E3%83%AB%3ABM4%28%E4%BD%9C%E6%88%90%E8%80%85%E6%83%85%E5%A0%B1%E4%BB%98%E3%81%8D%29.pdf), [発表のブログ記事](https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0%3ADeltaEta22223/BM4%E3%81%AE%E5%81%9C%E6%AD%A2%E6%80%A7%E8%A8%BC%E6%98%8E) — [bms-wo-sigma-1](https://github.com/koteitan/bms-wo-sigma-1/tree/a5fd68e4825e7134bd5624f930d8243574a73b79) は、安定なラベルの定義（定義 18.1）と展開による降下（命題 19.1）を用いている。
- 新井敏康, [An ordinal analysis of Π<sub>N</sub>-Collection](https://arxiv.org/pdf/2311.12459v4#page=2), arXiv:2311.12459v4 (2025) — 定理 1.4 を参考に、有限段階の値の上限を取った。新井氏の二階算術は従属選択を含む。

### 定義と Lean による形式化

- BashicuHyudora, [BASIC言語による巨大数のまとめ](https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0%3ABashicuHyudora/BASIC%E8%A8%80%E8%AA%9E%E3%81%AB%E3%82%88%E3%82%8B%E5%B7%A8%E5%A4%A7%E6%95%B0%E3%81%AE%E3%81%BE%E3%81%A8%E3%82%81#%E3%83%90%E3%82%B7%E3%82%AF%E8%A1%8C%E5%88%97%E6%95%B0%28Bashicu_matrix_number%29) — BMS の原定義。
- Koteitan, [バシク行列の数式的定義](https://googology.fandom.com/ja/wiki/ユーザーブログ:Koteitan/バシク行列の数式的定義) — 列の先祖関係を求めるための親の定義。
- koteitan, [bms-wo-sigma-1](https://github.com/koteitan/bms-wo-sigma-1/blob/a5fd68e4825e7134bd5624f930d8243574a73b79/Por/Reflection.lean#L47) — 有限図式のコピー規則は、`Por.reflect` の有限反映に着想を得た。
- Adam P. Goucher, [The proof-theoretic ordinal of Z₂ and the Bashicu matrix system](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0) — 証明論的順序数の定義、降下の証明書、定理 `z2_eq_bm4` を Lean の証明で使用した。

参照した版、Lean コードの改変箇所、著作権表示は [THIRD_PARTY.md](THIRD_PARTY.md) にまとめた。
