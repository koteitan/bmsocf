[← Back](../README.md) | [Chinese (Simplified)](../zh-hans/03-lower.md) | [Chinese (Traditional)](../zh-hant/03-lower.md) | [English](../en/03-lower.md) | [Japanese](../ja/03-lower.md) | [Korean](../ko/03-lower.md)

# 6. 由 BMS 得到的下界 — $`\lvert Z_2\rvert \le \psi_{\mathrm{FR}}(J_\omega)`$

[概述](../README-zh-hans.md) | [有限反映与坍缩函数的定义](01-def.md) | [上界](02-upper.md)

到这里才用到 BM4 的展开。我们考虑参数为任意自然数、确实改变矩阵的所有展开，无需使用定义大数的激活函数。序型的比较采用去除全零行的 [GeneratedArray](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation/BMS/WellFoundedness.lean) 和 `GeneratedStrictDescent`。

将行数不超过 $`h`$ 的矩阵 $`M`$ 的各列从左到右依次作为图式 $`D_h(M)`$ 的点。[第 1 节](01-def.md#图式与初始假设)的初始边集合 $`A_k(D_h(M))`$ 由所有满足以下条件的数对 $`(i,j)`$ 组成。从第 $`j`$ 列出发，沿第 $`k`$ 行的父关系追溯一次或多次，就能到达第 $`i`$ 列。父关系采用 Koteitan 的《Bashicu 矩阵的数学定义》。行和列均从 0 开始计数，不存在的行的初始边集合为空。

展开不会增加行数。由 [expansionAccepted](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/StandardCertificate.lean)，每次真正的展开都有如下下降的证明。

```math
D_h(M[n]) \lt_h D_h(M)
```

这里用到的反映就是[第 1 节](01-def.md)的同时复制。若分别反映坏块的各列，就无法保证列之间的边得到保留。

令 $`\rho_h(D) = \sup \{\rho_h(E)+1 \mid E \lt_h D\}`$。将生成矩阵 $`M`$ 在 BM4 中的位置记为 $`\mathrm{pos}(M)`$，则

```math
\mathrm{pos}(M) \le \rho_h(D_h(M)).
```

事实上，每个小于 $`M`$ 的矩阵都可通过有限次真正的展开得到，因此相应图式的秩严格减小。对 $`M`$ 作良基归纳即可。

另一方面，对任何以 $`D`$ 结尾且标注全为空位的合法词 $`t`$，都有 $`\rho_h(D) \le \psi(t)`$。对每个 $`E \lt_h D`$，可以附上一份证明来延长这个词。延长后的词小于 $`t`$，且支集为空，因此坍缩值也严格减小。于是可以对 $`D`$ 作良基归纳。特别地，只含 $`D`$ 的单字母词小于根。将 $`h`$ 层图式的集合记为 $`\mathcal D_h`$，就有如下估计。

```math
\begin{aligned}
\lvert Z_2\rvert &= \mathrm{otp}(\mathrm{BM4}) \cr
&\le \sup_{h \lt \omega}\ \sup_{D \in \mathcal D_h} \bigl(\rho_h(D)+1\bigr) \cr
&\le \sup_{h \lt \omega} \psi(J_h) \cr
&= \psi(J_\omega).
\end{aligned}
```

结合[第 5 节](02-upper.md)即可得到主定理的等式。中间出现的图式秩的上确界也是同一个值。单个矩阵的位置与某个特定词的坍缩值未必相等。

## 主定理与推论

由 `FR.equality`、`FR.roots_eq`、`FR.height_eq` 和 `FR.sup_types`，第 6 节的图式秩的上确界 $`\delta`$ 也满足下列等式。

```math
\begin{aligned}
\lvert Z_2\rvert &= \delta = \psi_{\mathrm{FR}}(J_\omega) \cr
&= \sup_{h \lt \omega} \psi_{\mathrm{FR}}(J_h) \cr
&= \sup_{h \lt \omega} \mathrm{otp}(\mathrm{OT}_h).
\end{aligned}
```

此外，`FR.fragment_lt` 说明每个片段的序型都严格小于 $`\lvert Z_2\rvert`$。`#print axioms FR.equality` 的输出仅包含 `propext`、`Classical.choice` 和 `Quot.sound`。

## Lean 形式化

| 文件 | Lean 验证的内容 |
| --- | --- |
| [Reflection.lean](../Reflection.lean) | 标准模型中全部图式的良基性 `step_wf`，任意模型内部的极小元 `internalMinimum`，BM4 的位置估计 `position_le`，证明 $`\mathrm{z2Ordinal} \le \mathrm{height}`$ 的 `lower`，用词的值控制秩的充分条件 `pathBound` |

---

[概述](../README-zh-hans.md) | [有限反映与坍缩函数的定义](01-def.md) | [上界](02-upper.md)
