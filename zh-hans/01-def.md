[← Back](../README.md) | [Chinese (Simplified)](../zh-hans/01-def.md) | [Chinese (Traditional)](../zh-hant/01-def.md) | [English](../en/01-def.md) | [Japanese](../ja/01-def.md) | [Korean](../ko/01-def.md)

# $`\lvert Z_2\rvert`$ 的坍缩函数定义

[概述](../README-zh-hans.md) | [上界](02-upper.md) | [下界](03-lower.md)

## 1. 仅由有限反映生成的树

### 图式与初始假设

**图式的点与宽度**　固定层数 $`h`$，设 $`h,w`$ 均为非负整数。将从左到右排列的 $`w`$ 个互异符号 $`c_0,\ldots,c_{w-1}`$ 称为图式 $`D`$ 的**点**。将点的集合记为 $`V_D`$，把这个集合的元素个数定义为图式的**宽度**。

```math
V_D=\{c_i\mid 0\le i\lt w\},\qquad
\mathrm{width}(D)=\lvert V_D\rvert=w.
```

宽度为 0 时，$`V_D=\varnothing`$。上界符号 $`B`$ 和稍后通过有限反映得到的副本都不计入 $`V_D`$。

**初始边**　在每一层 $`k\lt h`$，任意选取从左向右的有向点对，将相应的下标对组成的集合记为 $`A_k(D)`$。

```math
A_k(D) \subseteq \{(i,j)\in\mathbb N^2 \mid i \lt j \lt w\}.
```

若 $`(i,j)\in A_k(D)`$，就在第 $`k`$ 层从点 $`c_i`$ 向点 $`c_j`$ 画一条**初始边**。这个集合可以为空。

$`x \mathrel{◁}_k y`$ 表示命题“在第 $`k`$ 层有一条从 $`x`$ 到 $`y`$ 的边”。这个命题既可以作为初始边来假设，也可以用下面的推理规则导出。

用以下三条规则从图式读出初始假设。**横线上方写前提，下方写结论。**

```math
\frac{i \lt j \lt w}{c_i \lt c_j}
\qquad
\frac{i \lt w}{c_i \lt B}
\qquad
\frac{(i,j)\in A_k(D)}{c_i \mathrel{◁}_k c_j}
```

**例**　设图式只有一层，宽度为 3，且 $`A_0(D)=\{(0,1),(1,2)\}`$。两条初始边是 $`c_0 \mathrel{◁}_0 c_1`$ 和 $`c_1 \mathrel{◁}_0 c_2`$。由下面的传递律可得 $`c_0 \mathrel{◁}_0 c_2`$，此时仍有 $`(0,2)\notin A_0(D)`$。

### 推理规则

从这三类初始假设出发，按以下规则导出新命题。

#### 1. 传递律

```math
\frac{x \lt y \qquad y \lt z}{x \lt z}
\qquad
\frac{x \mathrel{◁}_k y \qquad y \mathrel{◁}_k z}{x \mathrel{◁}_k z}
```

#### 2. 由边推出次序

```math
\frac{x \mathrel{◁}_k y}{x \lt y}
```

#### 3. 有限反映

固定有限序列 $`X=(X_i)_{i\lt p}`$，将有限序列 $`Y=(Y_j)_{j\lt q}`$ 整体复制到 $`a`$ 下方。两个序列都可以为空，也都允许有重复项。

**共同前提**　在第 $`n \lt h`$ 层，用 $`P=P_n(a,b;X,Y)`$ 表示以下条件同时成立。

```math
\frac{a \mathrel{◁}_n b \qquad
      (X_i \lt a)_{i\lt p} \qquad
      (a \le Y_j \lt b)_{j\lt q}}
     {P_n(a,b;X,Y)}
```

要对下标范围内的所有分量证明相应的前提。要证明 $`a \le Y_j`$，可以确认两个符号相同，也可以导出 $`a \lt Y_j`$。

**副本的位置**　对 $`P`$，构造一个与 $`Y`$ 等长的副本 $`Y'`$。**在以下所有规则中，对同一个 $`P`$ 都使用同一个 $`Y'`$。**

```math
\frac{P}{Y'_j \lt a}
\qquad
\frac{P}{X_i \lt Y'_j}
```

**保持从 $`X`$ 出发的边**

```math
\frac{P \qquad X_i \mathrel{◁}_k Y_j}
     {X_i \mathrel{◁}_k Y'_j}
```

**保持 $`Y`$ 内部的次序和边**

```math
\frac{P \qquad Y_i \lt Y_j}
     {Y'_i \lt Y'_j}
\qquad
\frac{P \qquad Y_i \mathrel{◁}_k Y_j}
     {Y'_i \mathrel{◁}_k Y'_j}
```

**保持指向上端点的边**　以上规则中的 $`k`$ 可以是任意一层。只有下面这条将上端点从 $`b`$ 移到 $`a`$ 的规则限于低于 $`n`$ 的层。

```math
\frac{P \qquad Y_j \mathrel{◁}_m b \qquad m \lt n}
     {Y'_j \mathrel{◁}_m a}
```

**例**　假设 $`a \mathrel{◁}_1 b`$ 和 $`a \mathrel{◁}_0 b`$，取 $`n=1`$、$`X=()`$、$`Y=(a)`$。由规则 2 得 $`a \lt b`$，故 $`P=P_1(a,b;(),(a))`$ 成立。由于 $`Y_0=a`$，以下两个结论对同一个点 $`Y'_0`$ 成立。

```math
\frac{P}{Y'_0 \lt a}
\qquad
\frac{P \qquad a \mathrel{◁}_0 b \qquad 0 \lt 1}
     {Y'_0 \mathrel{◁}_0 a}
```

### 图式的下降

设 $`\Gamma=(\varphi_0,\ldots,\varphi_{N-1})`$ 是从图式 $`D`$ 的初始假设出发的有限证明。每一行或者读出一个初始假设，或者用先前各行作为前提进行推理。$`\Gamma\vdash\varphi`$ 表示 $`\varphi`$ 在这个证明中出现。

```math
\Gamma\vdash\varphi
\iff \exists t\lt N\ (\varphi_t=\varphi).
```

**下降前后的宽度**　将层数同为 $`h`$ 的两个图式记为 $`D=(w,e)`$ 和 $`E=(v,f)`$。第一个分量是宽度，第二个分量是[初始边的编码](#图式与证明的编码)。

```math
\mathrm{width}(D)=\lvert V_D\rvert=w,\qquad \mathrm{width}(E)=\lvert V_E\rvert=v.
```

将 $`E`$ 的点从左到右依次记为 $`c'_0,\ldots,c'_{v-1}`$，给每个点 $`c'_i`$ 赋予标签 $`z_i`$。当 $`v=0`$ 时，标签序列为空。

**下降条件**　设 $`D`$ 的上界为 $`B`$。若能在严格小于它的某个上界 $`B'`$ 之下放置 $`E`$ 的各点，并保持次序和初始边，就记为 $`E\lt_h D`$。具体地说，存在同一个证明 $`\Gamma`$ 和一组标签 $`B',z_0,\ldots,z_{v-1}`$，满足以下所有条件。

```math
\begin{aligned}
&\Gamma\vdash B'\lt B, \cr
&\Gamma\vdash z_i\lt B' && (i\lt v), \cr
&\Gamma\vdash z_i\lt z_j && (i\lt j\lt v), \cr
&\Gamma\vdash z_i\mathrel{◁}_k z_j
  && (k\lt h,\ (i,j)\in A_k(E)).
\end{aligned}
```

宽度无须减小。例如，以 $`a\lt b\lt B`$ 和 $`a\mathrel{◁}_0 b`$ 为初始假设，令 $`Y=(a)`$。起初令 $`X`$ 为空序列，每次复制前把此前复制得到的所有点都放入 $`X`$。对任意 $`v\ge 1`$，均可导出

```math
z_0\lt\cdots\lt z_{v-1}\lt a\lt B
```

当 $`v=0`$ 时，只需 $`a\lt B`$。取 $`B'=a`$，即可从宽度为 2 的图式下降到没有初始边且宽度为任意有限值的图式。

### 图式与证明的编码

为了在下一节比较词，先固定图式与证明的自然数编码。定义双射 $`\pi\colon\mathbb N^2\to\mathbb N`$ 和单射 $`p\colon\mathbb N^2\to\mathbb N`$ 如下。

```math
\pi(i,j)=
\begin{cases}
j^2+i & (i \lt j), \cr
i^2+i+j & (j \le i),
\end{cases}
\qquad
p(i,j)=(i+j)^2+i.
```

用 $`\pi`$ 将图式或证明编码为一个数，在证明内部使用 $`p`$。用 Gödel 的 $`\beta`$ 函数读取有限序列的分量。

```math
\beta(\pi(u,v),t)=u\bmod\bigl(1+(t+1)v\bigr).
```

设图式 $`D=(w,e)`$ 的宽度为 $`w`$，初始边的编码为 $`e`$。对 $`k\lt h`$，定义

```math
\begin{aligned}
A_k(D)&=\{(i,j)\mid i,j\lt w,\ \beta(e,p(k,p(i,j)))=1\}, \cr
\mathcal D_h
&=\{D=(w,e)\in\mathbb N^2\mid
  \forall k\lt h\ \forall(i,j)\in A_k(D)\ (i\lt j)\}, \cr
\mathrm{code}(D)&=\pi(w,e).
\end{aligned}
```

Gödel 的 $`\beta`$ 函数可以编码任意有限序列。因此，无论怎样选取初始边，都存在表示这一选择的 $`e`$。即使所有层的初始边都相同，只要编码 $`e`$ 不同，就视为不同的图式。

**树的每条边都附有下降的证明。** 把所有能见证从 $`D`$ 下降到 $`E`$ 的证明和标签一起编码，所得编码的集合记为 $`\mathcal C_h(D,E)`$。编码方式见[附录](#下降证明的编码)。

```math
E\lt_h D \iff \mathcal C_h(D,E)\ne\varnothing.
```

### 良基性的依据

对固定的 $`h`$，使用 Goucher 关于有限图式反映的以下两个结果。将图式 $`D`$ 放入良序 $`(W,\lt_W)`$ 时，把能使各点在其下保持列序和各层初始边的所有上界组成的集合记为 $`U(D)`$。将 $`W`$ 上第 $`k`$ 层的关系记为 $`\mathrel{◁}^{W}_k`$，则有

```math
b\in U(D) \iff b\in W\ \land
\exists(z_i)_{i\lt w}\in W^w
\begin{cases}
z_i\lt_W b & (i\lt w),\cr
z_i\lt_W z_j & (i\lt j\lt w),\cr
z_i\mathrel{◁}^{W}_k z_j & (k\lt h,\ (i,j)\in A_k(D)).
\end{cases}
```

存在同时满足以下两个条件的良序 $`W`$ 及各层的关系。

```math
\begin{aligned}
&\exists b_0\in W\ \forall D\in\mathcal D_h\ (b_0\in U(D)), \cr
&E\lt_h D\ \land\ b\in U(D)
  \implies \exists b'\lt_W b\ (b'\in U(E)).
\end{aligned}
```

第一式给出所有图式的共同上界。第二式表明，随着图式下降，可以降低实现图式所需的上界。

对非空的 $`S\subseteq\mathcal D_h`$，令

```math
b_*=\min_{\lt_W}\{b\in W\mid \exists D\in S\ (b\in U(D))\}
```

取满足 $`b_*\in U(D)`$ 的 $`D\in S`$。若 $`E\in S`$ 且 $`E\lt_h D`$，则第二式与 $`b_*`$ 的最小性矛盾。因此 $`D`$ 是 $`S`$ 的极小元。这个论证在[第 5 节](02-upper.md)使用的 $`Z_2`$ 的每个模型内部也成立。

## 2. 坍缩前的序

### 带有限反映证书的词

在良序 $`X`$ 中加入比所有元素都小的空位 $`\bot`$，记所得的序为 $`X_\bot`$。一个字母是一个有序对 $`(d,x)\in\mathbb N\times X_\bot`$。$`d`$ 编码图式和证书，$`x`$ 是可以任意填写的标注。

$`T_h(X)`$ 包含空词 $`\varepsilon`$ 和所有满足以下条件的长度为 $`\ell\ge 1`$ 的词 $`u=\langle(d_i,x_i)\rangle_{i\lt\ell}`$。要求存在图式序列 $`D_0,\ldots,D_{\ell-1}\in\mathcal D_h`$ 和证书序列 $`c_1,\ldots,c_{\ell-1}\in\mathbb N`$，使得

```math
\begin{aligned}
d_0 &= \mathrm{code}(D_0), \cr
d_i &= \pi(\mathrm{code}(D_i),c_i)
    && (1 \le i \lt \ell), \cr
&c_i\in\mathcal C_h(D_{i-1},D_i)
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
\mathrm{need}(t)&=\sup\{\xi+1\mid \xi\in K(t)\}.
\end{aligned}
```

空集的上确界取 0。例如，标注为 $`\bot,3,\omega`$ 时，下界为 $`\omega+1`$。$`K(t)\lt b`$ 表示所有非空标注均小于 $`b`$，等价于 $`\mathrm{need}(t)\le b`$。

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
&\mathrm{need}(t)\le b \cr
&{}\land \forall s\in S_t(b)\;\bigl(\psi_{\mathrm{FR}}(s)\lt b\bigr)
\end{aligned}
\right\}
}
```

候选值必须超过 $`t`$ 的所有非空标注，也必须超过仅用小于 $`b`$ 的标注就能写出的所有先行词的坍缩值。取满足这两个条件的最小 $`b`$。右端只引用 $`s\lt_F t`$ 处的值。

特别地，$`J_\omega`$ 的支集为空，需要考虑所有有限层数的词。该点的坍缩值为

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
\alpha_t &= \mathrm{otp}\bigl(\{s\in F(\Omega)\mid s\lt_F t\},\lt_F\bigr), \cr
\widehat\psi_{\mathrm{FR}} &\colon \mathrm{otp}(F(\Omega))\to\Omega,
&\widehat\psi_{\mathrm{FR}}(\alpha_t)&=\psi_{\mathrm{FR}}(t).
\end{aligned}
```

仅第一个字母就能标注任意可数序数，故已有 $`\alpha_{J_0}\ge\Omega`$。下面证明坍缩值总是可数的。

### 最小值的存在性

固定 $`t`$，假设所有先行词的坍缩值都已确定。定义中的最小值也可由以下迭代得到。

```math
\begin{aligned}
b_0 &= \mathrm{need}(t), \cr
b_{n+1} &= \sup\{\psi(s)+1\mid s\in S_t(b_n)\}, \cr
\psi(t) &= \sup_{n\lt\omega} b_n.
\end{aligned}
```

若 $`b`$ 可数，则 $`S_t(b)`$ 可数，因为其中的有限词只用到自然数、小于 $`b`$ 的序数和空位。因此每一步的值及其上确界 $`B=\sup_{n\lt\omega}b_n`$ 均可数。

设 $`s\in S_t(B)`$。支集是有限的，所以 $`\mathrm{need}(s)`$ 为 0 或后继序数。因此若 $`\mathrm{need}(s)\le B`$，就有某个 $`n`$ 使 $`\mathrm{need}(s)\le b_n`$。此时 $`\psi(s)\lt b_{n+1}\le B`$，故 $`B`$ 满足定义中的条件。反过来，对任何满足条件的 $`b`$，由归纳法得到 $`b_n\le b`$。因此 $`B`$ 是最小值。

### 各根的极限

各根的支集为空，故 $`\psi(J_h)\lt\psi(J_{h+1})\lt\psi(J_\omega)`$。反过来，令 $`b=\sup_{h\lt\omega}\psi(J_h)`$。若 $`s\in S_{J_\omega}(b)`$，则对充分大的 $`h`$，$`s\lt_F J_h`$ 和 $`K(s)\lt\psi(J_h)`$ 同时成立。因此 $`\psi(s)\lt\psi(J_h)\lt b`$。于是 $`b`$ 是最终点的候选值，故 $`\psi(J_\omega)=b`$。

## 4. 用有限项表示序数

### 小值示例

当 $`h`$ 为 0 时，最初两个数据 0 和 1 分别是 $`\pi(0,0)`$ 和 $`\pi(0,1)`$，都表示宽度为 0 的图式。由于没有可用来开始证明的假设，无法导出 $`B' \lt B`$，所以这两个词都不能延长。省略层数，将数据为 $`d`$、标注为 $`x`$ 的单字母词记为 $`[d,x]`$。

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

设 $`u=(i,\langle(d_j,a_j)\rangle_{j\lt\ell})`$。保留空位，将标注中的项替换为各自的值，再进行坍缩。

```math
\begin{aligned}
V(\bot)&=\bot,\cr
V(P(u))&=\psi\bigl(i,\langle(d_j,V(a_j))\rangle_{j\lt\ell}\bigr),\cr
\mathrm{sub}(u)&=\{a_j\mid j\lt\ell,\ a_j\ne\bot\}.
\end{aligned}
```

将 $`V(P(u))\lt V(P(v))`$ 简记为 $`P(u)\lt P(v)`$。比较时可用以下递推式。

```math
\begin{aligned}
P(u) \lt P(v) \iff {}&
\bigl(u \lt_F v \land \forall a \in \mathrm{sub}(u)\, (a \lt P(v))\bigr) \cr
&{}\lor \bigl(\exists b \in \mathrm{sub}(v)\, (P(u)=b \lor P(u) \lt b)\bigr).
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
\psi(J_h) \lt \mathrm{otp}(\mathrm{OT}_h) \le \psi(J_{h+1}).
```

左侧不等式来自无空隙性以及表示根本身的项。右侧不等式由所有参数均小于 $`J_{h+1}`$ 并对项作结构归纳得到。若要恰好得到严格小于 $`\psi(J_h)`$ 的初段，只需在任何位置都不允许 $`J_h`$ 出现，并把所有参数限制在 $`J_h`$ 以下。

## 附录

### 下降证明的编码

下面具体定义第 1 节的 $`\mathcal C_h(D,E)`$。表示点的自然数是符号的编号。要区分编号的大小和证明中导出的点的次序。

### 点与命题

将上界 $`B`$ 的编号定为 0，点 $`c_i`$ 的编号定为 $`1+p(0,i)`$。下文用同一个字母表示点及其编号。将一次有限反映的请求写成

```math
r=(n,a,b,u,v,f,g),\qquad
X_i=\beta(f,i)\ (i\lt u),\qquad
Y_j=\beta(g,j)\ (j\lt v)
```

其中 $`u,v`$ 分别为 $`X,Y`$ 的长度。将请求的编号 $`q_r`$ 和副本中各点的编号定义如下。

```math
\begin{aligned}
q_r &= p(n,p(a,p(b,p(p(u,f),p(v,g))))), \cr
Y'_j &= 1+p(1,p(q_r,j)) \qquad (j\lt v).
\end{aligned}
```

两个请求相同是指包括序列编码 $`f,g`$ 在内的七个分量都相同。使用请求时，对每个 $`j\lt v`$ 还要求满足以下关于**编号大小**的条件。

```math
\max\bigl(\{a,b\}\cup\{X_i\mid i\lt u\}\cup\{Y_i\mid i\lt v\}\bigr)
\lt Y'_j.
```

例如，$`Y'_j`$ 的编号大于 $`a`$ 的编号，而在点的次序中可导出 $`Y'_j\lt a`$。

用 $`\prec_s`$ 统一表示次序和各层的边。$`P_r`$ 表示第 1 节中对应于请求 $`r`$ 的共同前提。将命题 $`\varphi`$ 的编号记为 $`[\varphi]`$。

```math
\begin{aligned}
x\prec_0 y &\iff x\lt y, \cr
x\prec_{k+1} y &\iff x\mathrel{◁}_k y, \cr
[x\prec_s y] &= p(0,p(s,p(x,y))), \cr
[P_r] &= p(1,q_r).
\end{aligned}
```

### 推理记录

在证明的第 $`t`$ 行记录结论 $`\varphi_t`$ 以及表示所用规则及其参数的有限序列 $`L_t`$。表中的 $`r`$ 表示依次列出的七个分量。右栏要求的命题必须出现在第 $`t`$ 行之前。各下标均限于相应序列的范围。

| $`L_t`$ | $`\varphi_t`$ | 所需条件或先前的行 |
| --- | --- | --- |
| $`(0,i,j)`$ | $`c_i\lt c_j`$ | $`i\lt j\lt w`$ |
| $`(1,i)`$ | $`c_i\lt B`$ | $`i\lt w`$ |
| $`(2,k,i,j)`$ | $`c_i\mathrel{◁}_k c_j`$ | $`(i,j)\in A_k(D)`$ |
| $`(3,s,x,y,z)`$ | $`x\prec_s z`$ | $`x\prec_s y,\ y\prec_s z`$ |
| $`(4,k,x,y)`$ | $`x\lt y`$ | $`x\mathrel{◁}_k y`$ |
| $`(5,r)`$ | $`P_r`$ | $`a\mathrel{◁}_n b`$、所有分量的位置条件、编号大小的条件 |
| $`(6,r,i,j,X_i)`$ | $`X_i\lt Y'_j`$ | $`P_r`$ |
| $`(7,r,j)`$ | $`Y'_j\lt a`$ | $`P_r`$ |
| $`(8,r,i,j,X_i,Y_j,k)`$ | $`X_i\mathrel{◁}_k Y'_j`$ | $`P_r,\ X_i\mathrel{◁}_k Y_j`$ |
| $`(9,r,i,j,Y_i,Y_j,s)`$ | $`Y'_i\prec_s Y'_j`$ | $`P_r,\ Y_i\prec_s Y_j`$ |
| $`(10,r,j,Y_j,m)`$ | $`Y'_j\mathrel{◁}_m a`$ | $`P_r,\ Y_j\mathrel{◁}_m b,\ m\lt n`$ |

### 整个证明的编码

用 $`\lambda`$ 表示有限序列的编码。$`x::L`$ 表示在 $`L`$ 的开头加上 $`x`$ 所得的序列。

```math
\lambda(())=0,\qquad
\lambda(x::L)=1+\pi(x,\lambda(L)).
```

用数 $`d`$ 记录一个共 $`N`$ 行的证明中各行的结论，用数 $`l`$ 记录下降目标 $`E`$ 的各点的标签。这里记 $`w'=\mathrm{width}(E)`$。

```math
\begin{aligned}
\beta(d,t)&=[\varphi_t] && (t\lt N), \cr
\beta(l,i)&=z_i && (i\lt w'), \cr
T&=\lambda\bigl((\lambda(L_t))_{t\lt N}\bigr), \cr
c&=\pi(N,\pi(d,\pi(l,\pi(B',T)))).
\end{aligned}
```

$`\mathcal C_h(D,E)`$ 是满足下列要求的所有 $`c`$ 组成的集合。每一行都满足上表的条件，并且 $`\Gamma=(\varphi_t)_{t\lt N}`$ 与 $`B',(z_i)_{i\lt w'}`$ 满足第 1 节的四个下降条件。行数或参数个数不符的编码均排除在外。

要判断命题 $`\varphi`$ 是否在先前的行中出现，只需检查 $`\exists i\lt t\ (\beta(d,i)=[\varphi])`$。各规则的参数都包含在 $`L_t`$ 中，对序列所有分量的检查也以序列长度为界。因此 $`c\in\mathcal C_h(D,E)`$ 可用原始递归方法判定。

---

[概述](../README-zh-hans.md) | [上界](02-upper.md) | [下界](03-lower.md)
