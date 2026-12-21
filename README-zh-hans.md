[← Back](https://github.com/koteitan/bmsocf) | [Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 用 BMS 的有限反映定义 $`\lvert Z_2\rvert`$ 的序数坍缩函数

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
