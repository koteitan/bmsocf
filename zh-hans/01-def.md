[← Back](../README.md) | [Chinese (Simplified)](../zh-hans/01-def.md) | [Chinese (Traditional)](../zh-hant/01-def.md) | [English](../en/01-def.md) | [Japanese](../ja/01-def.md) | [Korean](../ko/01-def.md)

# $`\lvert Z_2\rvert`$ 的坍缩函数定义

[概述](../README-zh-hans.md) | [上界](02-upper.md) | [下界](03-lower.md)

## 1. 仅由有限反映生成的树

### 图式与下降

固定自然数 $`h`$。图式 $`D`$ 由有限序列 $`c_0 \lt \cdots \lt c_{w-1}`$ 和任意选取的带标记的边 $`R_k(c_i,c_j)`$ 构成。只有当 $`i \lt j`$ 且 $`k \lt h`$ 时才允许标记。宽度 $`w`$ 可以为 0。另设上界 $`B`$，并假设对每一列都有 $`c_i \lt B`$。

可用的推理规则包括序关系和各个 $`R_k`$ 的传递性、$`R_k(x,y) \implies x \lt y`$，以及以下有限反映规则。

```math
\frac{R_n(a,b) \qquad X_i \lt a \qquad a \le Y_j \lt b}
     {X_i \lt Y'_j \lt a}
```

```math
\begin{aligned}
R_k(X_i,Y_j) &\implies R_k(X_i,Y'_j), \cr
Y_i \lt Y_j &\implies Y'_i \lt Y'_j, \cr
R_k(Y_i,Y_j) &\implies R_k(Y'_i,Y'_j), \cr
R_m(Y_j,b) &\implies R_m(Y'_j,a) \qquad (m \lt n).
\end{aligned}
```

$`X`$ 和 $`Y`$ 是有限序列，可以为空，也允许重复。证明 $`a \le Y_j`$ 时，可以证明两个符号相同或严格不等式成立。一次复制同时确定全部输出，同一请求的同一位置总是指向同一个符号。特别地，最后一行将上端点从 $`b`$ 移到 $`a`$。提高一层进行反映，就能保留下一层通往上端点的边。

$`E \lt_h D`$ 表示能从 $`D`$ 的假设出发，用有限证明导出某个 $`B' \lt B`$ 及其下方的一列标签，使这列标签实现 $`E`$ 的全部列序关系和标记。宽度不必减小。

**例**　若 $`a \lt b \lt B`$ 且 $`R_0(a,b)`$，可将 $`Y=(a)`$ 复制到 $`a`$ 下方。最初令 $`X`$ 为空，随后将已得到的点放入 $`X`$。这样可以在 $`a`$ 下方依次排列任意有限个点。取 $`B'=a`$，即可从宽度为 2 的图式下降到任意有限宽度的无标记图式。若还有 $`R_1(a,b)`$，则在第 1 层复制还能得到 $`R_0(Y'_0,a)`$。

### 编码约定

规则和编码以 [CertificateSyntax.lean](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateSyntax.lean) 在标准自然数上的解释为准。图式用 $`(w,e)`$ 表示。$`e`$ 是用哥德尔 $`\beta`$ 函数读取边标记的编码，必须满足 `Forward`。即使不同的 $`e`$ 表示相同的边，也将它们区分开来。边的位置是 $`p(k,p(i,j))`$，其中 $`p(i,j)=(i+j)^2+i`$。该位置的值为 1 表示有标记。

下降关系采用同一文件的 $`\operatorname{Accepted}(h,w,e,w',e')`$。**树的每条边都附有证明。** 将自然数 $`c`$ 解码为 $`(n,\mathrm{pf},\mathrm{labels},b)`$ 和一张有限表，表中记录每行的规则编号与参数。检查 `Trace` 和 `Conclusion`，复制请求还须满足 `Smaller`。将这一检查记为 $`\operatorname{Check}_h(D,E,c)`$。

- 表和元组的外层编码使用向右嵌套的 Mathlib `Nat.pair`。空序列的编码为 0，首项为 $`x`$、余下序列为 $`\mathrm{xs}`$ 时编码为 $`1 + \operatorname{Nat.pair}(x,\operatorname{code}(\mathrm{xs}))`$。整个证书按 $`(n,\mathrm{pf},\mathrm{labels},b,\mathrm{rows})`$ 的顺序编码。$`\mathrm{rows}`$ 是逐行对数列编码得到的序列。规则按 `Rule` 中的声明顺序从 0 开始编号，数值参数也按声明顺序排列。请求展开为 `Request` 的七个分量。长度不符的表不予接受。
- 检查是原始递归的。$`\beta`$ 是全函数，因此每行的值唯一。`Seen` 搜索此前各行。对列的全称条件只需遍历指定宽度。规则参数从表中读取。在标准自然数上有 $`E \lt_h D \iff \exists c\,\operatorname{Check}_h(D,E,c)`$。因为行数有限，正向只需为每一行附上一个见证。
- 在标准自然数上，[Checker.lean](../Checker.lean) 中的 `verify_iff` 证明了数值检查 `verify` 与 `Check` 等价。对于非标准模型，[第 5 节](02-upper.md)给比较公式加上条件，要求读入词的每个字母时，所需的 `Accepted` 都成立。

### 下降关系为何良基

对每个 $`h`$，在 $`Z_2`$ 的任意模型中，每个非空图式集合都有关于 $`\lt_h`$ 的极小元。集合和有限性均在模型内部解释。证明用到以下两个事实。

1. [CertificateRank.initial](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateRank.lean) 给出良序 $`W`$ 和一个共同上界，在此上界之下可以实现任意 $`h`$ 层的前向图式。这里多用一层反映。
2. 给定 $`D`$ 的任意实现和一份通过检查的证明，`transfer` 在同一 $`W`$ 中给出 $`E`$ 的一个实现，其上界严格减小。

对给定的图式集合，用概括公理收集所有能实现其中至少一个图式的上界。达到最小上界的图式就是极小元。这样无需无限次选取最优实现。[Reflection.internalMinimum](../Reflection.lean) 形式化了这一论证。

## 2. 坍缩前的序

### 带有限反映证书的词

令 $`\mathcal D_h`$ 为第 1 节的 $`h`$ 层图式集合。为把图式与证书转换为字母，将 Mathlib 的 `Nat.pair` 记为 $`\pi`$。它与第 1 节确定边的位置所用的 $`p`$ 是两个不同的函数。

```math
\pi(i,j)=
\begin{cases}
j^2+i & (i \lt j), \cr
i^2+i+j & (j \le i),
\end{cases}
\qquad
\operatorname{code}((w,e))=\pi(w,e).
```

在良序 $`X`$ 中加入比所有元素都小的空位 $`\bot`$，记所得的序为 $`X_\bot`$。一个字母是一个有序对 $`(d,x)\in\mathbb N\times X_\bot`$。$`d`$ 编码图式和证书，$`x`$ 是可以任意填写的标注。

$`T_h(X)`$ 包含空词 $`\varepsilon`$ 和所有满足以下条件的长度为 $`\ell\ge 1`$ 的词 $`u=\langle(d_i,x_i)\rangle_{i\lt\ell}`$。要求存在图式序列 $`D_0,\ldots,D_{\ell-1}\in\mathcal D_h`$ 和证书序列 $`c_1,\ldots,c_{\ell-1}\in\mathbb N`$，使得

```math
\begin{aligned}
d_0 &= \operatorname{code}(D_0), \cr
d_i &= \pi(\operatorname{code}(D_i),c_i)
    && (1 \le i \lt \ell), \cr
&\operatorname{Check}_h(D_{i-1},D_i,c_i)
    && (1 \le i \lt \ell).
\end{aligned}
```

第一个字母指定起始图式，之后每个字母都证明一次由有限反映得到的下降。标注 $`x_i`$ 不影响证明的检查。

### 词与根的顺序

字母按字典序排列，先比较 $`d`$，相同时再比较 $`x`$。词采用 Kleene–Brouwer 序。$`a::u`$ 表示把字母 $`a`$ 加在词 $`u`$ 的开头所得的词。

```math
\begin{aligned}
a::u &\lt_{\mathrm{KB}} \varepsilon, \cr
a::u \lt_{\mathrm{KB}} b::v
&\iff a \lt_{\mathrm{lex}} b
 \lor (a=b \land u \lt_{\mathrm{KB}} v).
\end{aligned}
```

空词最大。每个词的真延长都比原词小。给定非空的词集合，若其中有非空词，就选最小的首字母，并对以该字母开头的词的剩余部分重复这一论证。首个图式确定后，图式严格下降，因此可以使用第 1 节的良基归纳法。若只有空词，它就是最小元。

将各个 $`T_h(X)`$ 按 $`h`$ 递增的顺序连接，最后加上最大元 $`J_\omega`$。

```math
\begin{aligned}
F(X) &= \left(\sum_{h\lt\omega} T_h(X)\right)+\{J_\omega\},
& J_h &= (h,\varepsilon), \cr
(i,u)\lt_F(j,v) &\iff i\lt j\lor(i=j\land u\lt_{\mathrm{KB}}v),
& (i,u)&\lt_F J_\omega .
\end{aligned}
```

## 3. 坍缩函数

令 $`\Omega=\omega_1`$ 为最小的不可数序数。坍缩函数 $`\psi_{\mathrm{FR}}\colon F(\Omega)\to\Omega`$ 的参数是层数与词组成的有序对 $`(h,u)`$ 或最大元 $`J_\omega`$。以下简记为 $`\psi=\psi_{\mathrm{FR}}`$。

### 标注决定的下界

参数 $`t`$ 的**支集** $`K(t)`$ 是所有非空标注的集合。图式和证书的编码不计入支集。

```math
\begin{aligned}
K\bigl(h,\langle(d_i,x_i)\rangle_{i\lt\ell}\bigr)
  &= \{x_i\mid i\lt\ell,\ x_i\ne\bot\}, \cr
K(J_h)&=K(J_\omega)=\varnothing, \cr
\operatorname{need}(t)&=\sup\{\xi+1\mid \xi\in K(t)\}.
\end{aligned}
```

空集的上确界取 0。例如，标注为 $`\bot,3,\omega`$ 时，下界为 $`\omega+1`$。$`K(t)\lt b`$ 表示所有非空标注均小于 $`b`$，等价于 $`\operatorname{need}(t)\le b`$。

### 沿有限反映树递归

对 $`b\lt\Omega`$，$`T_i(b)`$ 中只允许空位或小于 $`b`$ 的序数作为标注。将先于参数 $`t`$ 且符合这一限制的词组成的集合记为 $`S_t(b)`$。

```math
\begin{aligned}
S_{(h,u)}(b)
  &= \{(i,v)\mid i\lt h,\ v\in T_i(b)\} \cr
  &\quad{}\cup\{(h,v)\mid v\in T_h(b),\ v\lt_{\mathrm{KB}}u\}, \cr
S_{J_\omega}(b)
  &= \{(i,v)\mid i\lt\omega,\ v\in T_i(b)\}.
\end{aligned}
```

**定义**　沿 $`F(\Omega)`$ 的顺序，按下式递归定义 $`\psi_{\mathrm{FR}}(t)`$。

```math
\boxed{
\psi_{\mathrm{FR}}(t)
= \min\left\{ b\lt\Omega \;\middle|\;
\begin{aligned}
&\operatorname{need}(t)\le b \cr
&{}\land \forall s\in S_t(b)\;\bigl(\psi_{\mathrm{FR}}(s)\lt b\bigr)
\end{aligned}
\right\}
}
```

候选值必须超过 $`t`$ 的所有非空标注，也必须超过仅用小于 $`b`$ 的标注就能写出的所有先行词的坍缩值。取满足这两个条件的最小 $`b`$。右端只引用 $`s\lt_F t`$ 处的值。[FiniteReflection.lean](../FiniteReflection.lean) 中的 `FR.psiFR` 是将 $`F(\Omega)`$ 和 $`\operatorname{need}`$ 代入 [Collapse.lean](../Collapse.lean) 的 `Collapse.Data.psi` 所得的函数。

特别地，$`J_\omega`$ 的支集为空，考察范围涵盖所有有限层数的词。主定理中用到的值为

```math
\psi_{\mathrm{FR}}(J_\omega)
=\min\left\{b\lt\Omega \;\middle|\;
\forall h\lt\omega\ \forall u\in T_h(b)\;
\psi_{\mathrm{FR}}(h,u)\lt b
\right\}.
```

也可以直接以序数为参数。若 $`t`$ 之前的初段的序型为 $`\alpha_t`$，同一函数可写为

```math
\begin{aligned}
\alpha_t &= \operatorname{otp}\bigl(\{s\in F(\Omega)\mid s\lt_F t\},\lt_F\bigr), \cr
\widehat\psi_{\mathrm{FR}} &\colon \operatorname{otp}(F(\Omega))\to\Omega,
&\widehat\psi_{\mathrm{FR}}(\alpha_t)&=\psi_{\mathrm{FR}}(t).
\end{aligned}
```

仅第一个字母就能标注任意可数序数，故已有 $`\alpha_{J_0}\ge\Omega`$。下面证明坍缩值总是可数的。

### 最小值的存在性

固定 $`t`$，假设所有先行词的坍缩值都已确定。定义中的最小值也可由以下迭代得到。

```math
\begin{aligned}
b_0 &= \operatorname{need}(t), \cr
b_{n+1} &= \sup\{\psi(s)+1\mid s\in S_t(b_n)\}, \cr
\psi(t) &= \sup_{n\lt\omega} b_n.
\end{aligned}
```

若 $`b`$ 可数，则 $`S_t(b)`$ 可数，因为其中的有限词只用到自然数、小于 $`b`$ 的序数和空位。因此每一步的值及其上确界 $`B=\sup_{n\lt\omega}b_n`$ 均可数。

设 $`s\in S_t(B)`$。支集是有限的，所以 $`\operatorname{need}(s)`$ 为 0 或后继序数。因此若 $`\operatorname{need}(s)\le B`$，就有某个 $`n`$ 使 $`\operatorname{need}(s)\le b_n`$。此时 $`\psi(s)\lt b_{n+1}\le B`$，故 $`B`$ 满足定义中的条件。反过来，对任何满足条件的 $`b`$，由归纳法得到 $`b_n\le b`$。因此 $`B`$ 是最小值。

### 各根的极限

各根的支集为空，故 $`\psi(J_h)\lt\psi(J_{h+1})\lt\psi(J_\omega)`$。反过来，令 $`b=\sup_{h\lt\omega}\psi(J_h)`$。若 $`s\in S_{J_\omega}(b)`$，则对充分大的 $`h`$，$`s\lt_F J_h`$ 和 $`K(s)\lt\psi(J_h)`$ 同时成立。因此 $`\psi(s)\lt\psi(J_h)\lt b`$。于是 $`b`$ 是最终点的候选值，故 $`\psi(J_\omega)=b`$。

## 4. 用有限项表示序数

### 小值示例

当 $`h`$ 为 0 时，最初两个数据 0 和 1 分别是 $`\operatorname{Nat.pair}(0,0)`$ 和 $`\operatorname{Nat.pair}(0,1)`$，都表示宽度为 0 的图式。由于没有可用来开始证明的假设，无法导出 $`B' \lt B`$，所以这两个词都不能延长。省略层数，将数据为 $`d`$、标注为 $`x`$ 的单字母词记为 $`[d,x]`$。

```math
\begin{aligned}
\psi([0,\bot]) &= 0, \cr
\psi([0,x]) &= x+1 \qquad (x \lt \Omega), \cr
\psi([1,\bot]) &= \omega.
\end{aligned}
```

对第二行，假设小于 $`x`$ 的每个 $`y`$ 对应的值已是 $`y+1`$，则 $`x+1`$ 就是最小候选值。用第 3 节的迭代验证第三行。令 $`t=[1,\bot]`$，则先于 $`t`$ 的词只有数据为 0 的词。即使 $`b=0`$ 也可以使用空位。

```math
\begin{aligned}
S_t(b) &= \{[0,\bot]\}\cup\{[0,x]\mid x\lt b\}, \cr
b_0 &= 0, \cr
b_{n+1} &= \sup\bigl(\{1\}\cup\{x+2\mid x\lt b_n\}\bigr).
\end{aligned}
```

因此 $`b_n=n`$，得到 $`\psi([1,\bot])=\sup_{n\lt\omega}n=\omega`$。

### 项及其比较

一个项写作 $`P(u)`$。$`u`$ 由层数 $`h`$ 和一个合法词组成。每个字母可留空或填入已经构造的项。允许空词。最终点 $`J_\omega`$ 不出现在项中。以下固定 $`h`$。在片段 $`\mathrm{OT}_h`$ 中，层数限制在 0 至 $`h`$ 之间，**嵌套的项也受此限制**。

将标注中的项替换为各自的值，再对所得参数应用 $`\psi`$，就得到项的值。比较时无需计算序数。$`\operatorname{sub}(u)`$ 表示直接写在 $`u`$ 各字母上的项的集合。

```math
\begin{aligned}
P(u) \lt P(v) \iff {}&
\bigl(u \lt_F v \land \forall a \in \operatorname{sub}(u)\, (a \lt P(v))\bigr) \cr
&{}\lor \bigl(\exists b \in \operatorname{sub}(v)\, (P(u)=b \lor P(u) \lt b)\bigr).
\end{aligned}
```

$`\lt_F`$ 是第 2 节的比较关系。标注之间的比较递归使用这条规则。相等性由语法是否一致来判定。每次递归都会减小两个项的大小之和。

**正确性**　设语义上的参数为 $`s`$ 和 $`t`$。若右端第一个条件成立，由封闭性得到 $`\psi(s) \lt \psi(t)`$。若第二个条件成立，所标注的值本身也小于 $`\psi(t)`$。反过来，假设 $`\psi(s) \lt \psi(t)`$。若 $`s \lt t`$，则 $`K(s) \lt \psi(s) \lt \psi(t)`$。若 $`t \lt s`$，则 $`K(t) \lt \psi(s)`$ 会与封闭性矛盾，故第二个条件成立。此外，若 $`s \lt t`$ 且两者取值相同，也会与封闭性矛盾。因此 $`\psi`$ 是单射。对项的大小之和作归纳，就能同时证明比较和相等性判定的正确性。

**无空隙**　设 $`a \lt \psi(J_h)`$。考虑下列条件。

```math
s \le J_h,\qquad K(s) \lt a,\qquad a \le \psi(s)
```

选取满足这些条件的第一个 $`s`$。根本身就是候选者，所以这样的参数存在。由 $`s`$ 的最小性，$`a`$ 满足 $`s`$ 处的坍缩条件，因此 $`\psi(s) = a`$，且 $`s \lt J_h`$。支集中的每个值均小于 $`a`$，对 $`a`$ 作归纳即可用项表示这些值。

**片段的上端**　若将 $`P(J_h)`$ 本身写在一个字母上，所得的值就超过 $`\psi(J_h)`$。因此对整个 $`\mathrm{OT}_h`$ 使用如下估计。

```math
\psi(J_h) \lt \operatorname{otp}(\mathrm{OT}_h) \le \psi(J_{h+1}).
```

左侧不等式来自无空隙性以及表示根本身的项。右侧不等式由所有参数均小于 $`J_{h+1}`$ 并对项作结构归纳得到。若要恰好得到严格小于 $`\psi(J_h)`$ 的初段，只需在任何位置都不允许 $`J_h`$ 出现，并把所有参数限制在 $`J_h`$ 以下。

## Lean 形式化

| 文件 | Lean 验证的内容 |
| --- | --- |
| [Collapse.lean](../Collapse.lean) | 在满足有限支集上界与可数性条件的一般良序上定义 $`\psi`$，证明封闭性、最小性、比较公式、单射性、无空隙性、根的极限、词的极小元 `kb_min` 和项的良基归纳 `terms_wf` |
| [FiniteReflection.lean](../FiniteReflection.lean) | 证书与下降的对应 `step_iff`，具体的 $`F(\Omega)`$ 的良基性 `head_wf`，坍缩函数 `psiFR`，根的极限 `limit`，[第 6 节](03-lower.md)的下界 `FR.lower` |
| [Terms.lean](../Terms.lean) | 有限项 $`\mathrm{OT}_h`$ 与值的唯一性，第 4 节的序型上下界 `root_lt_type` 和 `type_le_next`，所有片段的上确界 `sup_types`，从各片段的嵌入得到上界的 `upper_of_covered` |
| [Compare.lean](../Compare.lean) | 有限项的比较函数 `before`，以及合法项的比较结果与序数大小一致的定理 `before_iff` |

## 与已有构造的关系

- [bms-wo-sigma-1 中的 Por.reflect](https://github.com/koteitan/bms-wo-sigma-1/blob/a5fd68e4825e7134bd5624f930d8243574a73b79/Por/Reflection.lean) 将内部的边和较低层的上端点谓词作为一个有限图式同时反映。第 1 节采用其中的正信息。若 $`Y`$ 含重复项，可对不同的点按升序反映，再恢复原来的索引。固定 $`h`$ 时的可证性使用 `z2_eq_bm4` 的有限层解释。我们没有假设两个关系的外延相同。
- 坍缩条件属于 [Freund, Π¹₁-Comprehension as a Well-Ordering Principle, 定义 1.2 与命题 2.6](https://arxiv.org/pdf/1809.06759) 中的 Bachmann–Howard 类型。这里选用附有有限反映证明的下降序列作为输入，每个非空标注都是支集的元素。
- 在理论外固定有限阶段再取上确界的做法参考了[新井论文的定理 1.4](https://arxiv.org/pdf/2311.12459#page=2) 和 [oa-of-pi-n-collection-lean 的对应表](https://github.com/koteitan/oa-of-pi-n-collection-lean/blob/04b889b95cc7d6f319b3175add67936b1acb0b2e/notes/00-paper-map.md)。该论文在此处的 $`Z_2`$ 中包含依赖选择公理。本文固定使用 [Item1SchemaChallenge.Z2](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/SchemaChallenge.lean)。我们不主张 $`J_h`$ 与新井的 $`I_N`$ 存在对应关系，也不主张两个 $`\psi`$ 函数逐阶段一致。

---

[概述](../README-zh-hans.md) | [上界](02-upper.md) | [下界](03-lower.md)
