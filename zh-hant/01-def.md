[← Back](../README.md) | [Chinese (Simplified)](../zh-hans/01-def.md) | [Chinese (Traditional)](../zh-hant/01-def.md) | [English](../en/01-def.md) | [Japanese](../ja/01-def.md) | [Korean](../ko/01-def.md)

# $`\lvert Z_2\rvert`$ 的坍縮函數定義

[概述](../README-zh-hant.md) | [上界](02-upper.md) | [下界](03-lower.md)

## 1. 僅由有限反映生成的樹

### 圖式與初始假設

**圖式的點與寬度**　固定層數 $`h`$，設 $`h,w`$ 均為非負整數。將從左到右排列的 $`w`$ 個互異符號 $`c_0,\ldots,c_{w-1}`$ 稱為圖式 $`D`$ 的**點**。將點的集合記為 $`V_D`$，把這個集合的元素個數定義為圖式的**寬度**。

```math
V_D=\{c_i\mid 0\le i\lt w\},\qquad
\mathrm{width}(D)=\lvert V_D\rvert=w.
```

寬度為 0 時，$`V_D=\varnothing`$。上界符號 $`B`$ 和稍後通過有限反映得到的副本都不計入 $`V_D`$。

**初始邊**　在每一層 $`k\lt h`$，任意選取從左向右的有向點對，將相應的下標對組成的集合記為 $`A_k(D)`$。

```math
A_k(D) \subseteq \{(i,j)\in\mathbb N^2 \mid i \lt j \lt w\}.
```

若 $`(i,j)\in A_k(D)`$，就在第 $`k`$ 層從點 $`c_i`$ 向點 $`c_j`$ 畫一條**初始邊**。這個集合可以為空。

$`x \mathrel{◁}_k y`$ 表示命題「在第 $`k`$ 層有一條從 $`x`$ 到 $`y`$ 的邊」。這個命題既可以作為初始邊來假設，也可以用下面的推理規則導出。

用以下三條規則從圖式讀出初始假設。**橫線上方寫前提，下方寫結論。**

```math
\frac{i \lt j \lt w}{c_i \lt c_j}
\qquad
\frac{i \lt w}{c_i \lt B}
\qquad
\frac{(i,j)\in A_k(D)}{c_i \mathrel{◁}_k c_j}
```

**例**　設圖式只有一層，寬度為 3，且 $`A_0(D)=\{(0,1),(1,2)\}`$。兩條初始邊是 $`c_0 \mathrel{◁}_0 c_1`$ 和 $`c_1 \mathrel{◁}_0 c_2`$。由下面的傳遞律可得 $`c_0 \mathrel{◁}_0 c_2`$，此時仍有 $`(0,2)\notin A_0(D)`$。

### 推理規則

從這三類初始假設出發，按以下規則導出新命題。

#### 1. 傳遞律

```math
\frac{x \lt y \qquad y \lt z}{x \lt z}
\qquad
\frac{x \mathrel{◁}_k y \qquad y \mathrel{◁}_k z}{x \mathrel{◁}_k z}
```

#### 2. 由邊推出次序

```math
\frac{x \mathrel{◁}_k y}{x \lt y}
```

#### 3. 有限反映

固定有限序列 $`X=(X_i)_{i\lt p}`$，將有限序列 $`Y=(Y_j)_{j\lt q}`$ 整體複製到 $`a`$ 下方。兩個序列都可以為空，也都允許有重複項。

**共同前提**　在第 $`n \lt h`$ 層，用 $`P=P_n(a,b;X,Y)`$ 表示以下條件同時成立。

```math
\frac{a \mathrel{◁}_n b \qquad
      (X_i \lt a)_{i\lt p} \qquad
      (a \le Y_j \lt b)_{j\lt q}}
     {P_n(a,b;X,Y)}
```

要對下標範圍內的所有分量證明相應的前提。要證明 $`a \le Y_j`$，可以確認兩個符號相同，也可以導出 $`a \lt Y_j`$。

**副本的位置**　對 $`P`$，構造一個與 $`Y`$ 等長的副本 $`Y'`$。**在以下所有規則中，對同一個 $`P`$ 都使用同一個 $`Y'`$。**

```math
\frac{P}{Y'_j \lt a}
\qquad
\frac{P}{X_i \lt Y'_j}
```

**保持從 $`X`$ 出發的邊**

```math
\frac{P \qquad X_i \mathrel{◁}_k Y_j}
     {X_i \mathrel{◁}_k Y'_j}
```

**保持 $`Y`$ 內部的次序和邊**

```math
\frac{P \qquad Y_i \lt Y_j}
     {Y'_i \lt Y'_j}
\qquad
\frac{P \qquad Y_i \mathrel{◁}_k Y_j}
     {Y'_i \mathrel{◁}_k Y'_j}
```

**保持指向上端點的邊**　以上規則中的 $`k`$ 可以是任意一層。只有下面這條將上端點從 $`b`$ 移到 $`a`$ 的規則限於低於 $`n`$ 的層。

```math
\frac{P \qquad Y_j \mathrel{◁}_m b \qquad m \lt n}
     {Y'_j \mathrel{◁}_m a}
```

**例**　假設 $`a \mathrel{◁}_1 b`$ 和 $`a \mathrel{◁}_0 b`$，取 $`n=1`$、$`X=()`$、$`Y=(a)`$。由規則 2 得 $`a \lt b`$，故 $`P=P_1(a,b;(),(a))`$ 成立。由於 $`Y_0=a`$，以下兩個結論對同一個點 $`Y'_0`$ 成立。

```math
\frac{P}{Y'_0 \lt a}
\qquad
\frac{P \qquad a \mathrel{◁}_0 b \qquad 0 \lt 1}
     {Y'_0 \mathrel{◁}_0 a}
```

### 圖式的下降

設 $`\Gamma=(\varphi_0,\ldots,\varphi_{N-1})`$ 是從圖式 $`D`$ 的初始假設出發的有限證明。每一行或者讀出一個初始假設，或者用先前各行作為前提進行推理。$`\Gamma\vdash\varphi`$ 表示 $`\varphi`$ 在這個證明中出現。

```math
\Gamma\vdash\varphi
\iff \exists t\lt N\ (\varphi_t=\varphi).
```

**下降前後的寬度**　將層數同為 $`h`$ 的兩個圖式記為 $`D=(w,e)`$ 和 $`E=(v,f)`$。第一個分量是寬度，第二個分量是[初始邊的編碼](#圖式與證明的編碼)。

```math
\mathrm{width}(D)=\lvert V_D\rvert=w,\qquad \mathrm{width}(E)=\lvert V_E\rvert=v.
```

將 $`E`$ 的點從左到右依次記為 $`c'_0,\ldots,c'_{v-1}`$，給每個點 $`c'_i`$ 賦予標籤 $`z_i`$。當 $`v=0`$ 時，標籤序列為空。

**下降條件**　設 $`D`$ 的上界為 $`B`$。若能在嚴格小於它的某個上界 $`B'`$ 之下放置 $`E`$ 的各點，並保持次序和初始邊，就記為 $`E\lt_h D`$。具體地說，存在同一個證明 $`\Gamma`$ 和一組標籤 $`B',z_0,\ldots,z_{v-1}`$，滿足以下所有條件。

```math
\begin{aligned}
&\Gamma\vdash B'\lt B, \cr
&\Gamma\vdash z_i\lt B' && (i\lt v), \cr
&\Gamma\vdash z_i\lt z_j && (i\lt j\lt v), \cr
&\Gamma\vdash z_i\mathrel{◁}_k z_j
  && (k\lt h,\ (i,j)\in A_k(E)).
\end{aligned}
```

寬度無須減小。例如，以 $`a\lt b\lt B`$ 和 $`a\mathrel{◁}_0 b`$ 為初始假設，令 $`Y=(a)`$。起初令 $`X`$ 為空序列，每次複製前把此前複製得到的所有點都放入 $`X`$。對任意 $`v\ge 1`$，均可導出

```math
z_0\lt\cdots\lt z_{v-1}\lt a\lt B
```

當 $`v=0`$ 時，只需 $`a\lt B`$。取 $`B'=a`$，即可從寬度為 2 的圖式下降到沒有初始邊且寬度為任意有限值的圖式。

### 圖式與證明的編碼

為了在下一節比較詞，先固定圖式與證明的自然數編碼。定義雙射 $`\pi\colon\mathbb N^2\to\mathbb N`$ 和單射 $`p\colon\mathbb N^2\to\mathbb N`$ 如下。

```math
\pi(i,j)=
\begin{cases}
j^2+i & (i \lt j), \cr
i^2+i+j & (j \le i),
\end{cases}
\qquad
p(i,j)=(i+j)^2+i.
```

用 $`\pi`$ 將圖式或證明編碼為一個數，在證明內部使用 $`p`$。用 Gödel 的 $`\beta`$ 函數讀取有限序列的分量。

```math
\beta(\pi(u,v),t)=u\bmod\bigl(1+(t+1)v\bigr).
```

設圖式 $`D=(w,e)`$ 的寬度為 $`w`$，初始邊的編碼為 $`e`$。對 $`k\lt h`$，定義

```math
\begin{aligned}
A_k(D)&=\{(i,j)\mid i,j\lt w,\ \beta(e,p(k,p(i,j)))=1\}, \cr
\mathcal D_h
&=\{D=(w,e)\in\mathbb N^2\mid
  \forall k\lt h\ \forall(i,j)\in A_k(D)\ (i\lt j)\}, \cr
\mathrm{code}(D)&=\pi(w,e).
\end{aligned}
```

Gödel 的 $`\beta`$ 函數可以編碼任意有限序列。因此，無論怎樣選取初始邊，都存在表示這一選擇的 $`e`$。即使所有層的初始邊都相同，只要編碼 $`e`$ 不同，就視為不同的圖式。

**樹的每條邊都附有下降的證明。** 把所有能見證從 $`D`$ 下降到 $`E`$ 的證明和標籤一起編碼，所得編碼的集合記為 $`\mathcal C_h(D,E)`$。編碼方式見[附錄](#下降證明的編碼)。

```math
E\lt_h D \iff \mathcal C_h(D,E)\ne\varnothing.
```

### 良基性的依據

對固定的 $`h`$，使用 Goucher 關於有限圖式反映的以下兩個結果。將圖式 $`D`$ 放入良序 $`(W,\lt_W)`$ 時，把能使各點在其下保持列序和各層初始邊的所有上界組成的集合記為 $`U(D)`$。將 $`W`$ 上第 $`k`$ 層的關係記為 $`\mathrel{◁}^{W}_k`$，則有

```math
b\in U(D) \iff b\in W\ \land
\exists(z_i)_{i\lt w}\in W^w
\begin{cases}
z_i\lt_W b & (i\lt w),\cr
z_i\lt_W z_j & (i\lt j\lt w),\cr
z_i\mathrel{◁}^{W}_k z_j & (k\lt h,\ (i,j)\in A_k(D)).
\end{cases}
```

存在同時滿足以下兩個條件的良序 $`W`$ 及各層的關係。

```math
\begin{aligned}
&\exists b_0\in W\ \forall D\in\mathcal D_h\ (b_0\in U(D)), \cr
&E\lt_h D\ \land\ b\in U(D)
  \implies \exists b'\lt_W b\ (b'\in U(E)).
\end{aligned}
```

第一式給出所有圖式的共同上界。第二式表明，隨著圖式下降，可以降低實現圖式所需的上界。

對非空的 $`S\subseteq\mathcal D_h`$，令

```math
b_*=\min_{\lt_W}\{b\in W\mid \exists D\in S\ (b\in U(D))\}
```

取滿足 $`b_*\in U(D)`$ 的 $`D\in S`$。若 $`E\in S`$ 且 $`E\lt_h D`$，則第二式與 $`b_*`$ 的最小性矛盾。因此 $`D`$ 是 $`S`$ 的極小元。這個論證在[第 5 節](02-upper.md)使用的 $`Z_2`$ 的每個模型內部也成立。

## 2. 坍縮前的序

### 帶有限反映證書的詞

在良序 $`X`$ 中加入比所有元素都小的空位 $`\bot`$，記所得的序為 $`X_\bot`$。一個字母是一個有序對 $`(d,x)\in\mathbb N\times X_\bot`$。$`d`$ 編碼圖式和證書，$`x`$ 是可以任意填寫的標註。

$`T_h(X)`$ 包含空詞 $`\varepsilon`$ 和所有滿足以下條件的長度為 $`\ell\ge 1`$ 的詞 $`u=\langle(d_i,x_i)\rangle_{i\lt\ell}`$。要求存在圖式序列 $`D_0,\ldots,D_{\ell-1}\in\mathcal D_h`$ 和證書序列 $`c_1,\ldots,c_{\ell-1}\in\mathbb N`$，使得

```math
\begin{aligned}
d_0 &= \mathrm{code}(D_0), \cr
d_i &= \pi(\mathrm{code}(D_i),c_i)
    && (1 \le i \lt \ell), \cr
&c_i\in\mathcal C_h(D_{i-1},D_i)
    && (1 \le i \lt \ell).
\end{aligned}
```

第一個字母指定起始圖式，之後每個字母都證明一次由有限反映得到的下降。標註 $`x_i`$ 不影響證明的檢查。

### 詞與根的順序

字母按字典序排列，先比較 $`d`$，相同時再比較 $`x`$。詞採用 Kleene–Brouwer 序。$`a::u`$ 表示把字母 $`a`$ 加在詞 $`u`$ 的開頭所得的詞。

```math
\begin{aligned}
a::u &\lt_{\mathrm{KB}} \varepsilon, \cr
a::u \lt_{\mathrm{KB}} b::v
&\iff a \lt_{\mathrm{lex}} b
 \lor (a=b \land u \lt_{\mathrm{KB}} v).
\end{aligned}
```

空詞最大。每個詞的真延長都比原詞小。給定非空的詞集合，若其中有非空詞，就選最小的首字母，並對以該字母開頭的詞的剩餘部分重複這一論證。首個圖式確定後，圖式嚴格下降，因此可以使用第 1 節的良基歸納法。若只有空詞，它就是最小元。

將各個 $`T_h(X)`$ 按 $`h`$ 遞增的順序連接，最後加上最大元 $`J_\omega`$。

```math
\begin{aligned}
F(X) &= \left(\sum_{h\lt\omega} T_h(X)\right)+\{J_\omega\},
& J_h &= (h,\varepsilon), \cr
(i,u)\lt_F(j,v) &\iff i\lt j\lor(i=j\land u\lt_{\mathrm{KB}}v),
& (i,u)&\lt_F J_\omega .
\end{aligned}
```

## 3. 坍縮函數

令 $`\Omega=\omega_1`$ 為最小的不可數序數。坍縮函數 $`\psi_{\mathrm{FR}}\colon F(\Omega)\to\Omega`$ 的參數是層數與詞組成的有序對 $`(h,u)`$ 或最大元 $`J_\omega`$。以下簡記為 $`\psi=\psi_{\mathrm{FR}}`$。

### 標註決定的下界

參數 $`t`$ 的**支集** $`K(t)`$ 是所有非空標註的集合。圖式和證書的編碼不計入支集。

```math
\begin{aligned}
K\bigl(h,\langle(d_i,x_i)\rangle_{i\lt\ell}\bigr)
  &= \{x_i\mid i\lt\ell,\ x_i\ne\bot\}, \cr
K(J_h)&=K(J_\omega)=\varnothing, \cr
\mathrm{need}(t)&=\sup\{\xi+1\mid \xi\in K(t)\}.
\end{aligned}
```

空集的上確界取 0。例如，標註為 $`\bot,3,\omega`$ 時，下界為 $`\omega+1`$。$`K(t)\lt b`$ 表示所有非空標註均小於 $`b`$，等價於 $`\mathrm{need}(t)\le b`$。

### 沿有限反映樹遞迴

對 $`b\lt\Omega`$，$`T_i(b)`$ 中只允許空位或小於 $`b`$ 的序數作為標註。將先於參數 $`t`$ 且符合這一限制的詞組成的集合記為 $`S_t(b)`$。

```math
\begin{aligned}
S_{(h,u)}(b)
  &= \{(i,v)\mid i\lt h,\ v\in T_i(b)\} \cr
  &\quad{}\cup\{(h,v)\mid v\in T_h(b),\ v\lt_{\mathrm{KB}}u\}, \cr
S_{J_\omega}(b)
  &= \{(i,v)\mid i\lt\omega,\ v\in T_i(b)\}.
\end{aligned}
```

**定義**　沿 $`F(\Omega)`$ 的順序，按下式遞迴定義 $`\psi_{\mathrm{FR}}(t)`$。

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

候選值必須超過 $`t`$ 的所有非空標註，也必須超過僅用小於 $`b`$ 的標註就能寫出的所有先行詞的坍縮值。取滿足這兩個條件的最小 $`b`$。右端只引用 $`s\lt_F t`$ 處的值。

特別地，$`J_\omega`$ 的支集為空，需要考慮所有有限層數的詞。該點的坍縮值為

```math
\psi_{\mathrm{FR}}(J_\omega)
=\min\left\{b\lt\Omega \;\middle|\;
\forall h\lt\omega\ \forall u\in T_h(b)\;
\psi_{\mathrm{FR}}(h,u)\lt b
\right\}.
```

也可以直接以序數為參數。若 $`t`$ 之前的初段的序型為 $`\alpha_t`$，同一函數可寫為

```math
\begin{aligned}
\alpha_t &= \mathrm{otp}\bigl(\{s\in F(\Omega)\mid s\lt_F t\},\lt_F\bigr), \cr
\widehat\psi_{\mathrm{FR}} &\colon \mathrm{otp}(F(\Omega))\to\Omega,
&\widehat\psi_{\mathrm{FR}}(\alpha_t)&=\psi_{\mathrm{FR}}(t).
\end{aligned}
```

僅第一個字母就能標註任意可數序數，故已有 $`\alpha_{J_0}\ge\Omega`$。下面證明坍縮值總是可數的。

### 最小值的存在性

固定 $`t`$，假設所有先行詞的坍縮值都已確定。定義中的最小值也可由以下迭代得到。

```math
\begin{aligned}
b_0 &= \mathrm{need}(t), \cr
b_{n+1} &= \sup\{\psi(s)+1\mid s\in S_t(b_n)\}, \cr
\psi(t) &= \sup_{n\lt\omega} b_n.
\end{aligned}
```

若 $`b`$ 可數，則 $`S_t(b)`$ 可數，因為其中的有限詞只用到自然數、小於 $`b`$ 的序數和空位。因此每一步的值及其上確界 $`B=\sup_{n\lt\omega}b_n`$ 均可數。

設 $`s\in S_t(B)`$。支集是有限的，所以 $`\mathrm{need}(s)`$ 為 0 或後繼序數。因此若 $`\mathrm{need}(s)\le B`$，就有某個 $`n`$ 使 $`\mathrm{need}(s)\le b_n`$。此時 $`\psi(s)\lt b_{n+1}\le B`$，故 $`B`$ 滿足定義中的條件。反過來，對任何滿足條件的 $`b`$，由歸納法得到 $`b_n\le b`$。因此 $`B`$ 是最小值。

### 各根的極限

各根的支集為空，故 $`\psi(J_h)\lt\psi(J_{h+1})\lt\psi(J_\omega)`$。反過來，令 $`b=\sup_{h\lt\omega}\psi(J_h)`$。若 $`s\in S_{J_\omega}(b)`$，則對充分大的 $`h`$，$`s\lt_F J_h`$ 和 $`K(s)\lt\psi(J_h)`$ 同時成立。因此 $`\psi(s)\lt\psi(J_h)\lt b`$。於是 $`b`$ 是最終點的候選值，故 $`\psi(J_\omega)=b`$。

## 4. 用有限項表示序數

### 小值示例

當 $`h`$ 為 0 時，最初兩個資料 0 和 1 分別是 $`\pi(0,0)`$ 和 $`\pi(0,1)`$，都表示寬度為 0 的圖式。由於沒有可用來開始證明的假設，無法導出 $`B' \lt B`$，所以這兩個詞都不能延長。省略層數，將資料為 $`d`$、標註為 $`x`$ 的單字母詞記為 $`[d,x]`$。

```math
\begin{aligned}
\psi([0,\bot]) &= 0, \cr
\psi([0,x]) &= x+1 \qquad (x \lt \Omega), \cr
\psi([1,\bot]) &= \omega.
\end{aligned}
```

對第二行，假設小於 $`x`$ 的每個 $`y`$ 對應的值已是 $`y+1`$，則 $`x+1`$ 就是最小候選值。用第 3 節的迭代驗證第三行。令 $`t=[1,\bot]`$，則先於 $`t`$ 的詞只有資料為 0 的詞。即使 $`b=0`$ 也可以使用空位。

```math
\begin{aligned}
S_t(b) &= \{[0,\bot]\}\cup\{[0,x]\mid x\lt b\}, \cr
b_0 &= 0, \cr
b_{n+1} &= \sup\bigl(\{1\}\cup\{x+2\mid x\lt b_n\}\bigr).
\end{aligned}
```

因此 $`b_n=n`$，得到 $`\psi([1,\bot])=\sup_{n\lt\omega}n=\omega`$。

### 項及其比較

一個項寫作 $`P(u)`$。$`u`$ 由層數 $`h`$ 和一個合法詞組成。每個字母可留空或填入已經構造的項。允許空詞。最終點 $`J_\omega`$ 不出現在項中。以下固定 $`h`$。在片段 $`\mathrm{OT}_h`$ 中，層數限制在 0 至 $`h`$ 之間，**巢狀的項也受此限制**。

設 $`u=(i,\langle(d_j,a_j)\rangle_{j\lt\ell})`$。保留空位，將標註中的項替換為各自的值，再進行坍縮。

```math
\begin{aligned}
V(\bot)&=\bot,\cr
V(P(u))&=\psi\bigl(i,\langle(d_j,V(a_j))\rangle_{j\lt\ell}\bigr),\cr
\mathrm{sub}(u)&=\{a_j\mid j\lt\ell,\ a_j\ne\bot\}.
\end{aligned}
```

將 $`V(P(u))\lt V(P(v))`$ 簡記為 $`P(u)\lt P(v)`$。比較時可用以下遞推式。

```math
\begin{aligned}
P(u) \lt P(v) \iff {}&
\bigl(u \lt_F v \land \forall a \in \mathrm{sub}(u)\, (a \lt P(v))\bigr) \cr
&{}\lor \bigl(\exists b \in \mathrm{sub}(v)\, (P(u)=b \lor P(u) \lt b)\bigr).
\end{aligned}
```

$`\lt_F`$ 是第 2 節的比較關係。標註之間的比較遞迴使用這條規則。相等性由語法是否一致來判定。每次遞迴都會減小兩個項的大小之和。

**正確性**　設語義上的參數為 $`s`$ 和 $`t`$。若右端第一個條件成立，由封閉性得到 $`\psi(s) \lt \psi(t)`$。若第二個條件成立，所標註的值本身也小於 $`\psi(t)`$。反過來，假設 $`\psi(s) \lt \psi(t)`$。若 $`s \lt t`$，則 $`K(s) \lt \psi(s) \lt \psi(t)`$。若 $`t \lt s`$，則 $`K(t) \lt \psi(s)`$ 會與封閉性矛盾，故第二個條件成立。此外，若 $`s \lt t`$ 且兩者取值相同，也會與封閉性矛盾。因此 $`\psi`$ 是單射。對項的大小之和作歸納，就能同時證明比較和相等性判定的正確性。

**無空隙**　設 $`a \lt \psi(J_h)`$。考慮下列條件。

```math
s \le J_h,\qquad K(s) \lt a,\qquad a \le \psi(s)
```

選取滿足這些條件的第一個 $`s`$。根本身就是候選者，所以這樣的參數存在。由 $`s`$ 的最小性，$`a`$ 滿足 $`s`$ 處的坍縮條件，因此 $`\psi(s) = a`$，且 $`s \lt J_h`$。支集中的每個值均小於 $`a`$，對 $`a`$ 作歸納即可用項表示這些值。

**片段的上端**　若將 $`P(J_h)`$ 本身寫在一個字母上，所得的值就超過 $`\psi(J_h)`$。因此對整個 $`\mathrm{OT}_h`$ 使用如下估計。

```math
\psi(J_h) \lt \mathrm{otp}(\mathrm{OT}_h) \le \psi(J_{h+1}).
```

左側不等式來自無空隙性以及表示根本身的項。右側不等式由所有參數均小於 $`J_{h+1}`$ 並對項作結構歸納得到。若要恰好得到嚴格小於 $`\psi(J_h)`$ 的初段，只需在任何位置都不允許 $`J_h`$ 出現，並把所有參數限制在 $`J_h`$ 以下。

## 附錄

### 下降證明的編碼

下面具體定義第 1 節的 $`\mathcal C_h(D,E)`$。表示點的自然數是符號的編號。要區分編號的大小和證明中導出的點的次序。

### 點與命題

將上界 $`B`$ 的編號定為 0，點 $`c_i`$ 的編號定為 $`1+p(0,i)`$。下文用同一個字母表示點及其編號。將一次有限反映的請求寫成

```math
r=(n,a,b,u,v,f,g),\qquad
X_i=\beta(f,i)\ (i\lt u),\qquad
Y_j=\beta(g,j)\ (j\lt v)
```

其中 $`u,v`$ 分別為 $`X,Y`$ 的長度。將請求的編號 $`q_r`$ 和副本中各點的編號定義如下。

```math
\begin{aligned}
q_r &= p(n,p(a,p(b,p(p(u,f),p(v,g))))), \cr
Y'_j &= 1+p(1,p(q_r,j)) \qquad (j\lt v).
\end{aligned}
```

兩個請求相同是指包括序列編碼 $`f,g`$ 在內的七個分量都相同。使用請求時，對每個 $`j\lt v`$ 還要求滿足以下關於**編號大小**的條件。

```math
\max\bigl(\{a,b\}\cup\{X_i\mid i\lt u\}\cup\{Y_i\mid i\lt v\}\bigr)
\lt Y'_j.
```

例如，$`Y'_j`$ 的編號大於 $`a`$ 的編號，而在點的次序中可導出 $`Y'_j\lt a`$。

用 $`\prec_s`$ 統一表示次序和各層的邊。$`P_r`$ 表示第 1 節中對應於請求 $`r`$ 的共同前提。將命題 $`\varphi`$ 的編號記為 $`[\varphi]`$。

```math
\begin{aligned}
x\prec_0 y &\iff x\lt y, \cr
x\prec_{k+1} y &\iff x\mathrel{◁}_k y, \cr
[x\prec_s y] &= p(0,p(s,p(x,y))), \cr
[P_r] &= p(1,q_r).
\end{aligned}
```

### 推理記錄

在證明的第 $`t`$ 行記錄結論 $`\varphi_t`$ 以及表示所用規則及其參數的有限序列 $`L_t`$。表中的 $`r`$ 表示依次列出的七個分量。右欄要求的命題必須出現在第 $`t`$ 行之前。各下標均限於相應序列的範圍。

| $`L_t`$ | $`\varphi_t`$ | 所需條件或先前的行 |
| --- | --- | --- |
| $`(0,i,j)`$ | $`c_i\lt c_j`$ | $`i\lt j\lt w`$ |
| $`(1,i)`$ | $`c_i\lt B`$ | $`i\lt w`$ |
| $`(2,k,i,j)`$ | $`c_i\mathrel{◁}_k c_j`$ | $`(i,j)\in A_k(D)`$ |
| $`(3,s,x,y,z)`$ | $`x\prec_s z`$ | $`x\prec_s y,\ y\prec_s z`$ |
| $`(4,k,x,y)`$ | $`x\lt y`$ | $`x\mathrel{◁}_k y`$ |
| $`(5,r)`$ | $`P_r`$ | $`a\mathrel{◁}_n b`$、所有分量的位置條件、編號大小的條件 |
| $`(6,r,i,j,X_i)`$ | $`X_i\lt Y'_j`$ | $`P_r`$ |
| $`(7,r,j)`$ | $`Y'_j\lt a`$ | $`P_r`$ |
| $`(8,r,i,j,X_i,Y_j,k)`$ | $`X_i\mathrel{◁}_k Y'_j`$ | $`P_r,\ X_i\mathrel{◁}_k Y_j`$ |
| $`(9,r,i,j,Y_i,Y_j,s)`$ | $`Y'_i\prec_s Y'_j`$ | $`P_r,\ Y_i\prec_s Y_j`$ |
| $`(10,r,j,Y_j,m)`$ | $`Y'_j\mathrel{◁}_m a`$ | $`P_r,\ Y_j\mathrel{◁}_m b,\ m\lt n`$ |

### 整個證明的編碼

用 $`\lambda`$ 表示有限序列的編碼。$`x::L`$ 表示在 $`L`$ 的開頭加上 $`x`$ 所得的序列。

```math
\lambda(())=0,\qquad
\lambda(x::L)=1+\pi(x,\lambda(L)).
```

用數 $`d`$ 記錄一個共 $`N`$ 行的證明中各行的結論，用數 $`l`$ 記錄下降目標 $`E`$ 的各點的標籤。這裡記 $`w'=\mathrm{width}(E)`$。

```math
\begin{aligned}
\beta(d,t)&=[\varphi_t] && (t\lt N), \cr
\beta(l,i)&=z_i && (i\lt w'), \cr
T&=\lambda\bigl((\lambda(L_t))_{t\lt N}\bigr), \cr
c&=\pi(N,\pi(d,\pi(l,\pi(B',T)))).
\end{aligned}
```

$`\mathcal C_h(D,E)`$ 是滿足下列要求的所有 $`c`$ 組成的集合。每一行都滿足上表的條件，並且 $`\Gamma=(\varphi_t)_{t\lt N}`$ 與 $`B',(z_i)_{i\lt w'}`$ 滿足第 1 節的四個下降條件。行數或參數個數不符的編碼均排除在外。

要判斷命題 $`\varphi`$ 是否在先前的行中出現，只需檢查 $`\exists i\lt t\ (\beta(d,i)=[\varphi])`$。各規則的參數都包含在 $`L_t`$ 中，對序列所有分量的檢查也以序列長度為界。因此 $`c\in\mathcal C_h(D,E)`$ 可用原始遞迴方法判定。

---

[概述](../README-zh-hant.md) | [上界](02-upper.md) | [下界](03-lower.md)
