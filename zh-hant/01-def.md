[← Back](../README.md) | [Chinese (Simplified)](../zh-hans/01-def.md) | [Chinese (Traditional)](../zh-hant/01-def.md) | [English](../en/01-def.md) | [Japanese](../ja/01-def.md) | [Korean](../ko/01-def.md)

# $`\lvert Z_2\rvert`$ 的坍縮函數定義

[概述](../README-zh-hant.md) | [上界](02-upper.md) | [下界](03-lower.md)

## 1. 僅由有限反映生成的樹

### 圖式與下降

固定自然數 $`h`$。圖式 $`D`$ 由有限序列 $`c_0 \lt \cdots \lt c_{w-1}`$ 和任意選取的帶標記的邊 $`R_k(c_i,c_j)`$ 構成。只有當 $`i \lt j`$ 且 $`k \lt h`$ 時才允許標記。寬度 $`w`$ 可以為 0。另設上界 $`B`$，並假設對每一列都有 $`c_i \lt B`$。

可用的推理規則包括序關係和各個 $`R_k`$ 的傳遞性、$`R_k(x,y) \implies x \lt y`$，以及以下有限反映規則。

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

$`X`$ 和 $`Y`$ 是有限序列，可以為空，也允許重複。證明 $`a \le Y_j`$ 時，可以證明兩個符號相同或嚴格不等式成立。一次複製同時確定全部輸出，同一請求的同一位置總是指向同一個符號。特別地，最後一行將上端點從 $`b`$ 移到 $`a`$。提高一層進行反映，就能保留下一層通往上端點的邊。

$`E \lt_h D`$ 表示能從 $`D`$ 的假設出發，用有限證明導出某個 $`B' \lt B`$ 及其下方的一列標籤，使這列標籤實現 $`E`$ 的全部列序關係和標記。寬度不必減小。

**例**　若 $`a \lt b \lt B`$ 且 $`R_0(a,b)`$，可將 $`Y=(a)`$ 複製到 $`a`$ 下方。最初令 $`X`$ 為空，隨後將已得到的點放入 $`X`$。這樣可以在 $`a`$ 下方依次排列任意有限個點。取 $`B'=a`$，即可從寬度為 2 的圖式下降到任意有限寬度的無標記圖式。若還有 $`R_1(a,b)`$，則在第 1 層複製還能得到 $`R_0(Y'_0,a)`$。

### 編碼約定

規則和編碼以 [CertificateSyntax.lean](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateSyntax.lean) 在標準自然數上的解釋為準。圖式用 $`(w,e)`$ 表示。$`e`$ 是用哥德爾 $`\beta`$ 函數讀取邊標記的編碼，必須滿足 `Forward`。即使不同的 $`e`$ 表示相同的邊，也將它們區分開來。邊的位置是 $`p(k,p(i,j))`$，其中 $`p(i,j)=(i+j)^2+i`$。該位置的值為 1 表示有標記。

下降關係採用同一檔案的 $`\operatorname{Accepted}(h,w,e,w',e')`$。**樹的每條邊都附有證明。** 將自然數 $`c`$ 解碼為 $`(n,\mathrm{pf},\mathrm{labels},b)`$ 和一張有限表格，表中記錄每行的規則編號與參數。檢查 `Trace` 和 `Conclusion`，複製請求還須滿足 `Smaller`。將這一檢查記為 $`\operatorname{Check}_h(D,E,c)`$。

- 表和元組的外層編碼使用向右巢狀的 Mathlib `Nat.pair`。空序列的編碼為 0，首項為 $`x`$、餘下序列為 $`\mathrm{xs}`$ 時編碼為 $`1 + \operatorname{Nat.pair}(x,\operatorname{code}(\mathrm{xs}))`$。整個證書按 $`(n,\mathrm{pf},\mathrm{labels},b,\mathrm{rows})`$ 的順序編碼。$`\mathrm{rows}`$ 是逐行對數列編碼得到的序列。規則按 `Rule` 中的宣告順序從 0 開始編號，數值參數也按宣告順序排列。請求展開為 `Request` 的七個分量。長度不符的表不予接受。
- 檢查是原始遞迴的。$`\beta`$ 是全函數，因此每行的值唯一。`Seen` 搜尋此前各行。對列的全稱條件只需遍歷指定寬度。規則參數從表中讀取。在標準自然數上有 $`E \lt_h D \iff \exists c\,\operatorname{Check}_h(D,E,c)`$。因為行數有限，正向只需為每一行附上一個見證。
- 在標準自然數上，[Checker.lean](../Checker.lean) 中的 `verify_iff` 證明了數值檢查 `verify` 與 `Check` 等價。對於非標準模型，[第 5 節](02-upper.md)給比較公式加上條件，要求讀入詞的每個字母時，所需的 `Accepted` 都成立。

### 下降關係為何良基

對每個 $`h`$，在 $`Z_2`$ 的任意模型中，每個非空圖式集合都有關於 $`\lt_h`$ 的極小元。集合和有限性均在模型內部解釋。證明用到以下兩個事實。

1. [CertificateRank.initial](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateRank.lean) 給出良序 $`W`$ 和一個共同上界，在此上界之下可以實現任意 $`h`$ 層的前向圖式。這裡多用一層反映。
2. 給定 $`D`$ 的任意實現和一份通過檢查的證明，`transfer` 在同一 $`W`$ 中給出 $`E`$ 的一個實現，其上界嚴格減小。

對給定的圖式集合，用概括公理收集所有能實現其中至少一個圖式的上界。達到最小上界的圖式就是極小元。這樣無需無限次選取最優實現。[Reflection.internalMinimum](../Reflection.lean) 形式化了這一論證。

## 2. 坍縮前的序

### 帶有限反映證書的詞

令 $`\mathcal D_h`$ 為第 1 節的 $`h`$ 層圖式集合。為把圖式與證書轉換為字母，將 Mathlib 的 `Nat.pair` 記為 $`\pi`$。它與第 1 節確定邊的位置所用的 $`p`$ 是兩個不同的函數。

```math
\pi(i,j)=
\begin{cases}
j^2+i & (i \lt j), \cr
i^2+i+j & (j \le i),
\end{cases}
\qquad
\operatorname{code}((w,e))=\pi(w,e).
```

在良序 $`X`$ 中加入比所有元素都小的空位 $`\bot`$，記所得的序為 $`X_\bot`$。一個字母是一個有序對 $`(d,x)\in\mathbb N\times X_\bot`$。$`d`$ 編碼圖式和證書，$`x`$ 是可以任意填寫的標註。

$`T_h(X)`$ 包含空詞 $`\varepsilon`$ 和所有滿足以下條件的長度為 $`\ell\ge 1`$ 的詞 $`u=\langle(d_i,x_i)\rangle_{i\lt\ell}`$。要求存在圖式序列 $`D_0,\ldots,D_{\ell-1}\in\mathcal D_h`$ 和證書序列 $`c_1,\ldots,c_{\ell-1}\in\mathbb N`$，使得

```math
\begin{aligned}
d_0 &= \operatorname{code}(D_0), \cr
d_i &= \pi(\operatorname{code}(D_i),c_i)
    && (1 \le i \lt \ell), \cr
&\operatorname{Check}_h(D_{i-1},D_i,c_i)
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
\operatorname{need}(t)&=\sup\{\xi+1\mid \xi\in K(t)\}.
\end{aligned}
```

空集的上確界取 0。例如，標註為 $`\bot,3,\omega`$ 時，下界為 $`\omega+1`$。$`K(t)\lt b`$ 表示所有非空標註均小於 $`b`$，等價於 $`\operatorname{need}(t)\le b`$。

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
&\operatorname{need}(t)\le b \cr
&{}\land \forall s\in S_t(b)\;\bigl(\psi_{\mathrm{FR}}(s)\lt b\bigr)
\end{aligned}
\right\}
}
```

候選值必須超過 $`t`$ 的所有非空標註，也必須超過僅用小於 $`b`$ 的標註就能寫出的所有先行詞的坍縮值。取滿足這兩個條件的最小 $`b`$。右端只引用 $`s\lt_F t`$ 處的值。[FiniteReflection.lean](../FiniteReflection.lean) 中的 `FR.psiFR` 是將 $`F(\Omega)`$ 和 $`\operatorname{need}`$ 代入 [Collapse.lean](../Collapse.lean) 的 `Collapse.Data.psi` 所得的函數。

特別地，$`J_\omega`$ 的支集為空，考察範圍涵蓋所有有限層數的詞。主定理中用到的值為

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
\alpha_t &= \operatorname{otp}\bigl(\{s\in F(\Omega)\mid s\lt_F t\},\lt_F\bigr), \cr
\widehat\psi_{\mathrm{FR}} &\colon \operatorname{otp}(F(\Omega))\to\Omega,
&\widehat\psi_{\mathrm{FR}}(\alpha_t)&=\psi_{\mathrm{FR}}(t).
\end{aligned}
```

僅第一個字母就能標註任意可數序數，故已有 $`\alpha_{J_0}\ge\Omega`$。下面證明坍縮值總是可數的。

### 最小值的存在性

固定 $`t`$，假設所有先行詞的坍縮值都已確定。定義中的最小值也可由以下迭代得到。

```math
\begin{aligned}
b_0 &= \operatorname{need}(t), \cr
b_{n+1} &= \sup\{\psi(s)+1\mid s\in S_t(b_n)\}, \cr
\psi(t) &= \sup_{n\lt\omega} b_n.
\end{aligned}
```

若 $`b`$ 可數，則 $`S_t(b)`$ 可數，因為其中的有限詞只用到自然數、小於 $`b`$ 的序數和空位。因此每一步的值及其上確界 $`B=\sup_{n\lt\omega}b_n`$ 均可數。

設 $`s\in S_t(B)`$。支集是有限的，所以 $`\operatorname{need}(s)`$ 為 0 或後繼序數。因此若 $`\operatorname{need}(s)\le B`$，就有某個 $`n`$ 使 $`\operatorname{need}(s)\le b_n`$。此時 $`\psi(s)\lt b_{n+1}\le B`$，故 $`B`$ 滿足定義中的條件。反過來，對任何滿足條件的 $`b`$，由歸納法得到 $`b_n\le b`$。因此 $`B`$ 是最小值。

### 各根的極限

各根的支集為空，故 $`\psi(J_h)\lt\psi(J_{h+1})\lt\psi(J_\omega)`$。反過來，令 $`b=\sup_{h\lt\omega}\psi(J_h)`$。若 $`s\in S_{J_\omega}(b)`$，則對充分大的 $`h`$，$`s\lt_F J_h`$ 和 $`K(s)\lt\psi(J_h)`$ 同時成立。因此 $`\psi(s)\lt\psi(J_h)\lt b`$。於是 $`b`$ 是最終點的候選值，故 $`\psi(J_\omega)=b`$。

## 4. 用有限項表示序數

### 小值示例

當 $`h`$ 為 0 時，最初兩個資料 0 和 1 分別是 $`\operatorname{Nat.pair}(0,0)`$ 和 $`\operatorname{Nat.pair}(0,1)`$，都表示寬度為 0 的圖式。由於沒有可用來開始證明的假設，無法導出 $`B' \lt B`$，所以這兩個詞都不能延長。省略層數，將資料為 $`d`$、標註為 $`x`$ 的單字母詞記為 $`[d,x]`$。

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

將標註中的項替換為各自的值，再對所得參數應用 $`\psi`$，就得到項的值。比較時無需計算序數。$`\operatorname{sub}(u)`$ 表示直接寫在 $`u`$ 各字母上的項的集合。

```math
\begin{aligned}
P(u) \lt P(v) \iff {}&
\bigl(u \lt_F v \land \forall a \in \operatorname{sub}(u)\, (a \lt P(v))\bigr) \cr
&{}\lor \bigl(\exists b \in \operatorname{sub}(v)\, (P(u)=b \lor P(u) \lt b)\bigr).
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
\psi(J_h) \lt \operatorname{otp}(\mathrm{OT}_h) \le \psi(J_{h+1}).
```

左側不等式來自無空隙性以及表示根本身的項。右側不等式由所有參數均小於 $`J_{h+1}`$ 並對項作結構歸納得到。若要恰好得到嚴格小於 $`\psi(J_h)`$ 的初段，只需在任何位置都不允許 $`J_h`$ 出現，並把所有參數限制在 $`J_h`$ 以下。

## Lean 形式化

| 檔案 | Lean 驗證的內容 |
| --- | --- |
| [Collapse.lean](../Collapse.lean) | 在滿足有限支集上界與可數性條件的一般良序上定義 $`\psi`$，證明封閉性、最小性、比較公式、單射性、無空隙性、根的極限、詞的極小元 `kb_min` 和項的良基歸納 `terms_wf` |
| [FiniteReflection.lean](../FiniteReflection.lean) | 證書與下降的對應 `step_iff`，具體的 $`F(\Omega)`$ 的良基性 `head_wf`，坍縮函數 `psiFR`，根的極限 `limit`，[第 6 節](03-lower.md)的下界 `FR.lower` |
| [Terms.lean](../Terms.lean) | 有限項 $`\mathrm{OT}_h`$ 與值的唯一性，第 4 節的序型上下界 `root_lt_type` 和 `type_le_next`，所有片段的上確界 `sup_types`，從各片段的嵌入得到上界的 `upper_of_covered` |
| [Compare.lean](../Compare.lean) | 有限項的比較函數 `before`，以及合法項的比較結果與序數大小一致的定理 `before_iff` |

## 與已有構造的關係

- [bms-wo-sigma-1 中的 Por.reflect](https://github.com/koteitan/bms-wo-sigma-1/blob/a5fd68e4825e7134bd5624f930d8243574a73b79/Por/Reflection.lean) 將內部的邊和較低層的上端點謂詞作為一個有限圖式同時反映。第 1 節採用其中的正資訊。若 $`Y`$ 含重複項，可對不同的點按升序反映，再恢復原來的索引。固定 $`h`$ 時的可證性使用 `z2_eq_bm4` 的有限層解釋。我們沒有假設兩個關係的外延相同。
- 坍縮條件屬於 [Freund, Π¹₁-Comprehension as a Well-Ordering Principle, 定義 1.2 與命題 2.6](https://arxiv.org/pdf/1809.06759) 中的 Bachmann–Howard 類型。這裡選用附有有限反映證明的下降序列作為輸入，每個非空標註都是支集的元素。
- 在理論外固定有限階段再取上確界的做法參考了[新井論文的定理 1.4](https://arxiv.org/pdf/2311.12459#page=2) 和 [oa-of-pi-n-collection-lean 的對應表](https://github.com/koteitan/oa-of-pi-n-collection-lean/blob/04b889b95cc7d6f319b3175add67936b1acb0b2e/notes/00-paper-map.md)。該論文在此處的 $`Z_2`$ 中包含相依選擇公理。本文固定使用 [Item1SchemaChallenge.Z2](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/SchemaChallenge.lean)。我們不主張 $`J_h`$ 與新井的 $`I_N`$ 存在對應關係，也不主張兩個 $`\psi`$ 函數逐階段一致。

---

[概述](../README-zh-hant.md) | [上界](02-upper.md) | [下界](03-lower.md)
