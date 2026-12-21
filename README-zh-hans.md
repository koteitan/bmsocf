[← Back](https://github.com/koteitan/bmsocf) | [Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 用受 BMS 启发的有限反映定义 $`\lvert Z_2\rvert`$ 的序数坍缩函数

我们在 Lean 中证明了以下等式。FR 表示有限反映（finite reflection）。

```math
\lvert Z_2\rvert
= \psi_{\mathrm{FR}}(J_\omega)
= \sup_{h \lt \omega} \psi_{\mathrm{FR}}(J_h).
```

$`J_h`$ 是对 $`h`$ 层有限图式作反映所生成的树的根。构造这棵树时无需使用 Bashicu Matrix System（BMS）的矩阵或展开规则。允许在树的每个节点任意标注可数序数，便得到一个很大的良序。坍缩函数利用这些标注，为每个参数指定一个可数序数。

## 章节

1. [有限反映与坍缩函数的定义](zh-hans/01-def.md) — 有限反映、词的顺序与有限项记法
2. [上界](zh-hans/02-upper.md) — 项的编码与二阶算术中最小元原理的证明
3. [下界](zh-hans/03-lower.md) — 用有限图式的秩估计 BM4 中的位置

**主定理**　[Upper.lean](Upper.lean) 中的 `FR.upper` 给出上界，[FiniteReflection.lean](FiniteReflection.lean) 中的 `FR.lower` 给出下界。两者合起来得到第一个等式 `FR.equality`，第二个等式由 `FR.limit` 给出。

这里的 $`\lvert Z_2\rvert`$ 采用 [Z2BM4.Presentation 和 z2Ordinal](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Comparison.lean) 的定义。考虑自然数上的递归线性序，其比较关系由算术公式给出，且最小元原理在二阶算术中有希尔伯特式证明。取所有这类线性序的序型的上确界。下界证明用到同一项目的 [z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Equality.lean)。

## 重新验证

将 [apgoucher/z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0) 链接指向的版本放在与本仓库同级的 `z2_eq_bm4` 目录，先构建该项目。验证时使用该项目的 Lean 4.33.0-rc1 和 Mathlib。在本仓库的根目录运行以下命令。

```sh
leanman build -C .
```

## 参考文献

### 论文

- Anton Freund, [Π¹₁-Comprehension as a Well-Ordering Principle](https://arxiv.org/pdf/1809.06759v3#page=2), *Advances in Mathematics* **355** (2019), 106767 — 本文采用定义 1.2 中的 Bachmann–Howard 型坍缩条件和第 6–7 页的最小闭包构造。
- Rachel Hunter, [Well-Orderedness of the Bashicu Matrix System](https://arxiv.org/pdf/2307.04606v3), arXiv:2307.04606v3 (2024) — 定义 1.1 给出矩阵和展开规则，定理 2.7 证明 BMS 是良序。
- DH, 「Bashicu Matrix System ver. 4 の停止性と展開関係の整礎性」, 巨大数研究 Wiki (2026). [论文 PDF](https://googology.fandom.com/ja/wiki/%E3%83%95%E3%82%A1%E3%82%A4%E3%83%AB%3ABM4%28%E4%BD%9C%E6%88%90%E8%80%85%E6%83%85%E5%A0%B1%E4%BB%98%E3%81%8D%29.pdf), [发布博文](https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0%3ADeltaEta22223/BM4%E3%81%AE%E5%81%9C%E6%AD%A2%E6%80%A7%E8%A8%BC%E6%98%8E) — [bms-wo-sigma-1](https://github.com/koteitan/bms-wo-sigma-1/tree/a5fd68e4825e7134bd5624f930d8243574a73b79) 采用了稳定标号的定义（定义 18.1）和展开时的下降性质（命题 19.1）。
- Toshiyasu Arai, [An ordinal analysis of Π<sub>N</sub>-Collection](https://arxiv.org/pdf/2311.12459v4#page=2), arXiv:2311.12459v4 (2025) — 本文参考定理 1.4，取各有限阶段所得值的上确界。新井的二阶算术包含依赖选择公理。

### 定义与 Lean 形式化

- BashicuHyudora, [BASIC言語による巨大数のまとめ](https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0%3ABashicuHyudora/BASIC%E8%A8%80%E8%AA%9E%E3%81%AB%E3%82%88%E3%82%8B%E5%B7%A8%E5%A4%A7%E6%95%B0%E3%81%AE%E3%81%BE%E3%81%A8%E3%82%81#%E3%83%90%E3%82%B7%E3%82%AF%E8%A1%8C%E5%88%97%E6%95%B0%28Bashicu_matrix_number%29) — BMS 的原始定义。
- Koteitan, [バシク行列の数式的定義](https://googology.fandom.com/ja/wiki/ユーザーブログ:Koteitan/バシク行列の数式的定義) — 用于确定列之间祖先关系的父列定义。
- koteitan, [bms-wo-sigma-1](https://github.com/koteitan/bms-wo-sigma-1/blob/a5fd68e4825e7134bd5624f930d8243574a73b79/Por/Reflection.lean#L47) — 有限图式的复制规则受 `Por.reflect` 中有限反映的启发。
- Adam P. Goucher, [The proof-theoretic ordinal of Z₂ and the Bashicu matrix system](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0) — Lean 证明采用该项目的证明论序数定义、下降证书和定理 `z2_eq_bm4`。

所用版本、Lean 代码改动和版权声明见 [THIRD_PARTY.md](THIRD_PARTY.md)。
