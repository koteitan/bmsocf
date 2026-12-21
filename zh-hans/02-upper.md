[← Back](../README.md) | [Chinese (Simplified)](../zh-hans/02-upper.md) | [Chinese (Traditional)](../zh-hant/02-upper.md) | [English](../en/02-upper.md) | [Japanese](../ja/02-upper.md) | [Korean](../ko/02-upper.md)

# 5. 上界 — $`\psi_{\mathrm{FR}}(J_\omega) \le \lvert Z_2\rvert`$

[概述](../README-zh-hans.md) | [有限反映与坍缩函数的定义](01-def.md) | [下界](03-lower.md)

在理论外固定一个高度上限 $`h`$。将有限项 $`\mathrm{OT}_h`$ 嵌入自然数上的递归线性序，并在 $`Z_2`$ 中给出这个序的最小元原理的希尔伯特式证明。每个 $`h`$ 都有单独的证明。

## 标准自然数上的编码与比较

用 $`\pi`$ 表示 Mathlib 的 `Nat.pair`。项的编码记为 $`E`$，词的编码记为 $`Q`$，空位或项的编码记为 $`A`$。

```math
\begin{aligned}
E(P(i,u)) &= 1 + \pi(i,Q(u)), \cr
Q([]) &= 0, \cr
Q((n,a)::u) &= 1 + \pi(n,\pi(A(a),Q(u))), \cr
A(\bot) &= 0, \qquad A(t)=E(t).
\end{aligned}
```

$`E`$ 是单射，合法项的编码恰好是满足 `Codes.Active h` 的数。项的比较、词的比较以及词的所有标注是否都小于给定项的检查同时递归进行。每次递归调用都使两个输入编码的和减小，因此可以查阅按这个和从小到大计算的表。包括[附录](01-def.md#下降证明的编码)的证书检查在内，合法性判定和比较都是原始递归的。

先按自然数的顺序排列所有不是合法项编码的数，随后按[第 4 节](01-def.md)的顺序排列合法项的编码。将这个比较关系记为 $`R_h`$。表示空位的 0 小于任何合法项。在词的中途，还要给剩余的词附上前一个图式的编码，因为同一个数在词首和词中有不同的读法。

## 算术公式的附加条件

用算术公式表示原始递归函数与关系。为使任意模型中的函数输出唯一，有候选输出时取最小者，否则取 0。在标准自然数上，这与原函数一致。

令 $`G_h`$ 为 `Tables.termLaws` 与 `Tables.pathLaws` 的合取。两者都只对数进行量化。前者规定子项的编码较小、层数的上限以及[第 4 节](01-def.md)的比较规则等。后者要求对每个 $`i\le h`$，词的比较能分解为首字母和余下部分的比较，图式满足 `Forward`，且每次下降到下一个图式都满足 `Accepted`。选用如下算术公式来表示自然数上的序。

```math
\widehat R_h(x,y) \iff G_h \land R_h(x,y).
```

`Codes.Fits.sound` 证明 $`G_h`$ 在标准自然数上成立。因此这个公式在标准自然数上表示递归线性序。在 $`G_h`$ 为假的模型中，比较关系为空，每个非空集合都有极小元。以下考虑 $`G_h`$ 为真的模型。

## 模型内部的极小元

任取一个 Henkin 模型。以下所有集合都在模型的集合变量取值范围内选取，用概括公理证明所需集合的存在性。简记 $`R=R_h`$。

1. 令 $`A`$ 由不属于任何无极小元集合的数构成。也就是说，若一个集合的每个元素在同一集合内都有比它小的元素，就把这个集合的所有元素排除。$`A`$ 向下封闭。事实上，若 $`y\,R\,x`$ 且某个反例集合包含 $`y`$，那么向其中加入 $`x`$ 后仍是反例。由定义，$`A`$ 上的 $`R`$ 是良基的。
2. 只考虑直接子项都属于 $`A`$ 的项。假设存在没有极小元的非空词集合。在非空词中，先将首字母的数据值最小化，再将标注最小化，只保留以这个字母开头的词。去掉首字母后，剩余的词组成的集合仍无极小元。用概括公理收集所有具有这种反例的图式。按[第 1 节](01-def.md)选出极小图式，重复上述操作又可以下降到另一个这样的图式，矛盾。若先将层数最小化，参数的比较也有极小元。
3. 若有不属于 $`A`$ 的数，取其中按自然数顺序最小的一个，则它的直接子项都属于 $`A`$。在满足这一限制且不属于 $`A`$ 的数中选取参数极小的 $`y`$。比较参数时，不表示项的数同样按自然数顺序放在最前面。
4. 在满足 $`x\,R\,y`$ 且 $`x\notin A`$ 的数中，取按自然数顺序最小的 $`x`$。若比较式的第二个条件成立，就与 $`A`$ 的向下封闭性矛盾。若第一个条件成立，$`x`$ 的直接子项都小于 $`y`$，且编码也小于 $`x`$，故都属于 $`A`$。于是 $`x`$ 自身与 $`y`$ 的选取矛盾。对于不表示项的数，最前面的自然数顺序也会给出同样的矛盾。

因此每个模型中都存在所需的极小元。由具有数和集合两类变量的一阶逻辑的完备性，`Tables.proof` 给出希尔伯特式证明。`FR.covered` 将每个片段嵌入这一表示。结合[第 4 节](01-def.md)的结果得到

```math
\begin{aligned}
\psi(J_h) &\lt \mathrm{otp}(\mathrm{OT}_h) \le \lvert Z_2\rvert, \cr
\psi(J_\omega) &= \sup_{h\lt\omega}\mathrm{otp}(\mathrm{OT}_h)
\le \lvert Z_2\rvert.
\end{aligned}
```

## Lean 形式化

下表列出[第 1 至 4 节](01-def.md)的定义和上界证明所用的文件。

| 文件 | Lean 验证的内容 |
| --- | --- |
| [Collapse.lean](../Collapse.lean) | 在满足有限支集上界与可数性条件的一般良序上定义 $`\psi`$，证明封闭性、最小性、比较公式、单射性、无空隙性、根的极限、词的极小元 `kb_min` 和项的良基归纳 `terms_wf` |
| [FiniteReflection.lean](../FiniteReflection.lean) | 证书与下降的对应 `step_iff`，具体的 $`F(\Omega)`$ 的良基性 `head_wf`，坍缩函数 `psiFR`，根的极限 `limit`，[第 6 节](03-lower.md)的下界 `FR.lower` |
| [Terms.lean](../Terms.lean) | 有限项 $`\mathrm{OT}_h`$ 与值的唯一性，第 4 节的序型上下界 `root_lt_type` 和 `type_le_next`，所有片段的上确界 `sup_types`，从各片段的嵌入得到上界的 `upper_of_covered` |
| [Compare.lean](../Compare.lean) | 有限项的比较函数 `before`，以及合法项的比较结果与序数大小一致的定理 `before_iff` |
| [Internal.lean](../Internal.lean) | 在模型内部将极小元原理从图式传递到词，再从词传递到项的 `words`、`terms` 和 `minimum` |
| [Arithmetic.lean](../Arithmetic.lean) | 用算术公式表示数值函数和条件，证明它们在各模型中的解释 |
| [Guard.lean](../Guard.lean) | 带条件比较的最小元原理 `guarded_minimum`、希尔伯特式证明 `Tables.proof` 和 `Presentation` 的构造 |
| [Primitive.lean](../Primitive.lean) | 原始递归表的构造及其到算术公式的转换 |
| [Checker.lean](../Checker.lean) | 11 条规则的数值检查、与证书谓词的等价性 `verify_iff`、原始递归性 `verifyPR` |
| [Codes.lean](../Codes.lean) | 有限项的编码、合法性的两个方向 `names_active` 和 `active_names`、比较的一致性 `lt_iff` |
| [Recursive.lean](../Recursive.lean) | 数值编码上合法性判定和比较的原始递归性 `activePR`、`ltPR`、`lexPR` |
| [Upper.lean](../Upper.lean) | 各片段的嵌入 `FR.covered`、上界 `FR.upper` 和主定理 `FR.equality` |

[附录中的证书](01-def.md#下降证明的编码)所用的规则编号与 [FiniteReflection.lean](../FiniteReflection.lean#L42-L68) 的对应关系如下。

| 编号 | 作用 | 行的类型 |
| --- | --- | --- |
| 0–2 | 读出初始假设 | `order`、`bounded`、`ancestor` |
| 3–4 | 应用传递律、由边推出次序 | `trans`、`forget` |
| 5 | 检查有限反映的共同前提 $`P`$ | `prepare` |
| 6–10 | 导出副本的位置和边 | `prefixOrder`、`imageBound`、`prefixRow`、`inside`、`boundary` |

副本内部的次序和边的保持都由 `inside` 处理。规则和下降的定义采用 [CertificateSyntax.lean](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateSyntax.lean) 中的 `Rule` 和 `Accepted`。

[第 1 节的良基性论证](01-def.md#良基性的依据)用 [CertificateRank.initial](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateRank.lean#L26) 给出共同上界，用 [CertificateTraceSound.transfer](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateTraceSound.lean#L50) 降低上界。[Reflection.internalMinimum](../Reflection.lean) 证明模型内部存在极小元。

这里的递归性通过 Lean 的 `PrimrecRel` 和 `ComputablePred` 证明。可以直接运行 `Compare.lean` 中的 `before`。证书检查和合法性定义为命题，项目中不包含独立的检查程序。

## 与已有构造的关系

- [bms-wo-sigma-1 中的 Por.reflect](https://github.com/koteitan/bms-wo-sigma-1/blob/a5fd68e4825e7134bd5624f930d8243574a73b79/Por/Reflection.lean) 将内部的边和较低层的上端点谓词作为一个有限图式同时反映。第 1 节采用其中的正信息。若 $`Y`$ 含重复项，可对不同的点按升序反映，再恢复原来的索引。固定 $`h`$ 时的可证性使用 `z2_eq_bm4` 的有限层解释。我们没有假设两个关系的外延相同。
- 坍缩条件属于 [Freund, Π¹₁-Comprehension as a Well-Ordering Principle, 定义 1.2 与命题 2.6](https://arxiv.org/pdf/1809.06759) 中的 Bachmann–Howard 类型。这里选用附有有限反映证明的下降序列作为输入，每个非空标注都是支集的元素。
- 在理论外固定有限阶段再取上确界的做法参考了[新井论文的定理 1.4](https://arxiv.org/pdf/2311.12459#page=2) 和 [oa-of-pi-n-collection-lean 的对应表](https://github.com/koteitan/oa-of-pi-n-collection-lean/blob/04b889b95cc7d6f319b3175add67936b1acb0b2e/notes/00-paper-map.md)。该论文在此处的 $`Z_2`$ 中包含依赖选择公理。本文固定使用 [Item1SchemaChallenge.Z2](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/SchemaChallenge.lean)。我们不主张 $`J_h`$ 与新井的 $`I_N`$ 存在对应关系，也不主张两个 $`\psi`$ 函数逐阶段一致。

---

[概述](../README-zh-hans.md) | [有限反映与坍缩函数的定义](01-def.md) | [下界](03-lower.md)
