[← Back](https://github.com/koteitan/bmsocf) | [Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# BMS の有限反映から作る $`\lvert Z_2\rvert`$ の順序数崩壊関数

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

**主定理**　[Upper.lean](Upper.lean) の `FR.upper` が上界、[FiniteReflection.lean](FiniteReflection.lean) の `FR.lower` が下界である。両者を合わせた `FR.equality` が最初の等号を、`FR.limit` が右の等号を与える。

ここでの $`\lvert Z_2\rvert`$ は [Z2BM4.Presentation と z2Ordinal](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Comparison.lean) に従う。自然数上の再帰的な線形順序で、比較が算術式で与えられ、最小元原理に二階算術の Hilbert 証明があるものの順序型の上限である。下界には同プロジェクトの [z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Equality.lean) を使う。

## 再検査

[apgoucher/z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0) のリンク先のリビジョンを隣の `z2_eq_bm4` ディレクトリに置き、同プロジェクトをビルドしておく。検査には同プロジェクトの Lean 4.33.0-rc1 と Mathlib を使った。このリポジトリのルートから次を実行する。

```sh
leanman build -C .
```
