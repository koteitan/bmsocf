[← Back](../README-ja.md)

# 8. 添字付きの崩壊関数

[7 節の表](04-example.md)で使った $`\widehat\psi`$ を $`\widehat\psi_0`$ として、順序数 $`v`$ ごとに $`\widehat\psi_v`$ を定める。これで $`\Omega`$ 自体を式の中で作れる。

```math
\begin{aligned}
\widehat\psi_0(0)&=0, \cr
\widehat\psi_1(0)&=\Omega, \cr
\widehat\psi_2(0)&=\Omega_2, \cr
\widehat\psi_0(\widehat\psi_1(0))&=\omega, \cr
\widehat\psi_1(\widehat\psi_2(0))&=\Omega\cdot\omega.
\end{aligned}
```

## 添字が決める範囲

$`v\gt 0`$ に対して $`\Omega_v=\omega_v`$ とし、$`\Omega_1=\Omega`$ と書く。[2 節](01-def.md#2-崩壊前の順序)の $`F(X)`$ に渡す順序数 $`\kappa_v`$ と、崩壊値の下限 $`B_v`$ を次のように選ぶ。

```math
\kappa_v=\Omega_{v+1},\qquad
B_v=\begin{cases}
0 & (v=0), \cr
\Omega_v & (v\gt 0).
\end{cases}
```

書き込みには $`\kappa_v`$ 未満の順序数をすべて使える。例えば $`v=1`$ なら、可算順序数も書き込めるが、崩壊値は必ず $`\Omega`$ 以上になる。各 $`F(\kappa_v)`$ には従来どおりすべての有限層 $`h`$ と最終点 $`J_\omega`$ がある。添字 $`v`$ と層数 $`h`$ は独立である。

下限を設けるのは、異なる添字の値域を分けるためである。書き込みの上限だけを変えると、最初の位置ではどの添字でも 0 が最小の候補になってしまう。

## 順序数を引数とする定義

[3 節の崩壊条件](01-def.md#3-崩壊関数)を、各添字に応じた範囲で使う。

$`L_v=\mathrm{otp}(F(\kappa_v))`$ とする。$`\alpha\lt L_v`$ に対し、先行部分の順序型が $`\alpha`$ である点の書き込みの集合を $`K_v(\alpha)`$ と書く。空欄は含めない。$`K_v(\alpha)\lt b`$ は各書き込みが $`b`$ 未満という意味である。

```math
\boxed{
\widehat\psi_v(\alpha)=
\min\left\{b\in[B_v,\kappa_v)\;\middle|\;
\begin{aligned}
& K_v(\alpha)\lt b \cr
& {}\land\forall\beta\lt\alpha\,
  \bigl(K_v(\beta)\lt b\ \Rightarrow\ \widehat\psi_v(\beta)\lt b\bigr)
\end{aligned}
\right\}
}
```

先行する位置の値を同じ添字の中で参照する。別の添字の値は、その順序数が $`L_v`$ 未満なら引数として代入できる。この定義では、異なる添字を同時に閉包する規則は課していない。7 節の拡張 Buchholz の $`\psi_v`$ とは、すでに $`\widehat\psi_0(0)=0`$ と $`\psi_0(0)=1`$ で値が異なる。

**候補の存在**　まず $`B_v`$ 以上で $`K_v(\alpha)`$ の全要素を超える最小の値を $`b_0`$ とする。次に、$`\beta\lt\alpha`$ かつ $`K_v(\beta)\lt b_n`$ となる全位置について $`\widehat\psi_v(\beta)+1`$ の上限を取り、$`b_{n+1}`$ とする。空集合の上限は 0 とする。

各段階の対象は、自然数と $`b_n`$ 未満の書き込みからなる有限列で符号化できるので、高々 $`\aleph_v`$ 個である。$`\kappa_v`$ は非可算の正則な後続基数なので、各段階の値も、全段階の上限 $`b`$ も $`\kappa_v`$ 未満に収まる。$`K_v(\beta)\lt b`$ なら、書き込みは有限個なので、ある $`n`$ で $`K_v(\beta)\lt b_n`$ となる。従って $`\widehat\psi_v(\beta)\lt b_{n+1}\le b`$ であり、$`b`$ は候補になる。

**添字 0 と正の添字**　$`B_0=0`$ かつ $`\kappa_0=\Omega`$ なので $`\widehat\psi_0=\widehat\psi`$ である。どの添字でも位置 0 には書き込みがなく、先行する位置もない。従って $`\widehat\psi_v(0)=B_v`$ である。また、$`v\lt w`$ なら定義域内の任意の $`\alpha,\beta`$ について

```math
\widehat\psi_v(\alpha)\lt\Omega_{v+1}\le\Omega_w\le\widehat\psi_w(\beta).
```

## 最初の区間の計算

層 0 の先頭では、符号 0 の空欄が位置 0 にあり、次に書き込み $`x\lt\kappa_v`$ が順に並ぶ。符号 0 と 1 の図式はともに幅が 0 で、降下の証明書の最初の行を作れない。このため途中に延長が入らず、書き込み $`x`$ の位置は $`1+x`$、次の符号 1 の空欄の位置は $`1+\kappa_v=\kappa_v`$ である。

```math
\widehat\psi_v(1+x)=\max\{B_v+1+x,\ x+1\}.
```

実際、書き込み $`x`$ を超えるには $`x+1`$ 以上が必要になる。先行する書き込みはすべて $`x`$ 未満なので、空欄での値 $`B_v`$ から真に増加し、$`B_v+1+x`$ 以上にもなる。右辺の二つの式はどちらも $`x`$ について真に増加するので、その最大値で両条件を満たす。

例えば $`1+\omega=\omega`$、$`1+\Omega=\Omega`$ より

```math
\widehat\psi_1(\omega)=\Omega+\omega,\qquad
\widehat\psi_1(\Omega)=\Omega\cdot 2.
```

次の空欄では、$`B_v`$ を超え、すべての $`x\lt b`$ について上の最大値が $`b`$ 未満になる最小の $`b`$ を取る。$`A=B_v+1`$ と置くと、$`0\lt b`$ と $`x\lt b\Rightarrow A+x\lt b`$ から、$`A`$ の有限倍はすべて $`b`$ 未満になる。一方、$`A\cdot\omega`$ は極限順序数で、$`A+A\cdot\omega=A\cdot\omega`$ だから両条件を満たす。従って

```math
\widehat\psi_v(\widehat\psi_{v+1}(0))
=\widehat\psi_v(\Omega_{v+1})
=(B_v+1)\cdot\omega
=\begin{cases}
\omega & (v=0), \cr
\Omega_v\cdot\omega & (v\gt 0).
\end{cases}
```

## 添字を順に上げるとき

$`T_1=\omega,\ T_{n+1}=\omega^{T_n}`$ とする。添字 0 から始めて一つずつ上げると、次の関係がある。

```math
\begin{aligned}
\widehat\psi_0(\widehat\psi_1(0))&=\omega, \cr
\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(0)))&=\omega^{\omega^\omega}, \cr
\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(\widehat\psi_3(0))))&=\omega^{\omega^{\omega^\omega}}, \cr
\widehat\psi_0(\widehat\psi_1(\cdots\widehat\psi_n(0)\cdots))&=T_{n+1}\qquad(n\ge 2).
\end{aligned}
```

添字 2 まで進むと高さ 3 になる。高さ 2 には、$`\widehat\psi_0(\widehat\psi_1(\widehat\psi_1(0)))=\omega^\omega`$ のように添字 1 を繰り返す。有限の高さをどこまで増やしても $`\varepsilon_0`$ 未満であり、この列の極限が $`\varepsilon_0`$ である。

計算の要点は、$`v\gt 0`$ の段で高さが一つ増え、最後の $`v=0`$ の段で二つ増えることである。$`k\ge 1`$ とすると

```math
\begin{aligned}
\widehat\psi_v(\Omega_{v+1}\cdot T_k)&=\Omega_v\cdot T_{k+1}\qquad(v\gt0), \cr
\widehat\psi_0(\Omega\cdot T_k)&=T_{k+2}.
\end{aligned}
```

最初に $`\widehat\psi_{n-1}(\widehat\psi_n(0))=\Omega_{n-1}\cdot\omega`$ を使う。添字 1 までに高さは $`n-1`$ になり、最後に添字 0 で 2 増える。

### 非可算の倍数を入れる場合

$`v\gt0`$、$`B=\widehat\psi_v(0)`$、$`K=\widehat\psi_{v+1}(0)`$ と置く。表の SVO、LVO などで使うのは次の四つの値である。

```math
\begin{aligned}
\widehat\psi_v(K\cdot B)&=B^2, \cr
\widehat\psi_v(K\cdot(B+1))&=B^\omega, \cr
\widehat\psi_v(K\cdot(B\cdot2))&=B^B, \cr
\widehat\psi_v(K\cdot B^2)&=B^{B^B}.
\end{aligned}
```

特に $`v=1`$ の 2 行目に $`\widehat\psi_0`$ を適用すると SVO になる。4 行目は拡張 Buchholz の $`\psi_0`$ に渡すと LVO になる。後者の引数は $`\Omega^\Omega`$ 以上で、[7 節の位置の評価](04-calculation.md#単射性と引数の制約)により $`\widehat\psi_0`$ の定義域を超える。

<details>
<summary>区間ごとに残る候補を計算する証明</summary>

この節の計算は紙上の証明である。$`K=\kappa_v`$ とし、[7 節の幅 0 と幅 1 の計算](04-calculation.md#引数の区切り)で書き込みの範囲を $`K`$ に広げる。初めに長さ $`K`$ の区間が二つある。続いて幅 1 の図式で最初の書き込みを固定するごとに、長さ $`K`$ の区間が $`\omega`$ 個と、親自身の位置が 1 個並ぶ。

長さ $`K`$ の区間を $`\alpha`$ 個通過した時点を考える。途中の親の位置は個数に数えない。$`v\gt0`$ では $`1\le\alpha\le B^2`$、$`v=0`$ では $`1\le\alpha\lt\varepsilon_0`$ に限る。$`1+\delta=\alpha`$ として

```math
m_\alpha=\omega^{\omega^\delta},\qquad
h_\alpha=B_v\cdot\omega^\alpha,\qquad
C_\alpha=\{b\lt K\mid b\ge h_\alpha,\ b=m_\alpha\cdot\xi,\ \xi\gt0\}.
```

ここで $`C_\alpha`$ は、それまでの位置について閉包条件を満たす候補全体である。ただし親自身を通過した直後は先頭の 1 個を除く。これらの下限と倍数の単位は、いずれも $`K`$ 未満である。順序数のべき乗の濃度は底と指数の濃度および可算濃度の最大値以下だからである。以下、この主張を帰納法で示す。

**最初の区間**　書き込み $`x`$ の値は $`\max\{B_v+1+x,x+1\}`$ であった。従って残るのは正の極限順序数のうち $`B_v+1+b=b`$ を満たすもので、ちょうど $`C_1`$ である。

**次の区間**　候補集合を $`C`$ とする。区間の先頭の空欄と、書き込み $`y\lt b`$ に対し、$`C\cap b`$ から真に増加する値を取れれば $`b`$ は残る。必要十分条件は $`b\in C`$ かつ $`\mathrm{otp}(C\cap b)=b`$ である。必要性は単射性と増加性から従う。十分性は空欄には先頭、$`y`$ には 0 から数えて $`2\cdot y+2`$ 番目を割り当てればよい。$`b`$ は極限順序数なので、この番号は $`b`$ 未満であり、最小値を選ぶ実際の崩壊値はその割当て以下である。

$`m=m_\alpha,\ h=h_\alpha`$ と置く。$`C_\alpha`$ の増加列挙は $`h\ge m`$ なら $`\xi\mapsto h+m\cdot\xi`$、$`h\lt m`$ なら $`\xi\mapsto m\cdot(1+\xi)`$ である。実際、正の $`h`$ と $`m`$ はともに $`\omega`$ のべきである。極限順序数 $`b`$ がこの列挙の不動点になる条件は

```math
h+b=b,\qquad m\cdot b=b.
```

先頭の 1 個を除いても、極限番目の値は変わらない。第 1 条件は $`b\ge h\cdot\omega`$ と同値である。第 2 条件は、Cantor 標準形の最小の指数 $`r`$ について $`\omega^\delta+r=r`$、すなわち $`r\ge\omega^{\delta+1}`$ と同値である。従って次の候補は $`C_{\alpha+1}`$ となる。極限段では、下限と最小指数の条件をそれぞれ同時に満たすものを取ればよい。

**親の位置と書き込み**　最初の書き込みを動かすとき、0 から数えて $`i`$ 番目の書き込みは空欄か $`i`$ 以下である。この時点の区間数 $`\alpha`$ は $`i`$ 以上で、$`\min C_\alpha=\max\{h_\alpha,m_\alpha\}\gt\alpha`$ である。実際、$`v=0`$ では $`\alpha\lt\varepsilon_0`$ であり、$`v\gt0`$ では $`\alpha\lt B`$ なら $`h_\alpha\ge B`$、$`B\le\alpha\lt B^2`$ なら $`h_\alpha\ge B^2`$、$`\alpha=B^2`$ なら $`m_\alpha\gt B^2`$ である。従って最初の書き込みは候補を制限しない。親自身ではその時点の最小元を取り、次の区間への影響は上で見た先頭 1 個の除去だけである。極限段までに除いた値は次の区間でもう候補から外れている。

**位置の読み取り**　各親の位置が 1 個加わっても $`1+K=K`$ である。従って $`K\cdot\alpha`$ は、親がちょうどそこにあるときはその親の位置、それ以外は次の区間の先頭である。いずれも値は $`\max\{h_\alpha,m_\alpha\}`$ となる。無限の $`\alpha`$ では $`\delta=\alpha`$ である。

$`\alpha=T_k`$ なら $`m_\alpha=T_{k+2}`$ であり、正の添字では $`h_\alpha=B\cdot T_{k+1}`$ の方が大きい。非可算の四例では $`\omega^B=B`$ を使う。$`\alpha=B`$ なら $`h_\alpha=B^2`$、$`m_\alpha=B`$ である。残りの三例では $`m_\alpha`$ が大きく、その値は順に $`\omega^{B\cdot\omega}=B^\omega`$、$`\omega^{B^2}=B^B`$、$`\omega^{B^B}=B^{B^B}`$ となる。

</details>

## Lean での対応

- [Collapse.lean](../Collapse.lean) の `Collapse.Data.psi` が、下限を設けた最小の崩壊値を与える。
- [FiniteReflection.lean](../FiniteReflection.lean) の `FR.sparseAt` が各段階の個数を評価し、`FR.limitAt` が各添字で有限層の極限と最終点の値の一致を示す。
- [Indexed.lean](../Indexed.lean) の `FR.psiHat` が順序数を引数に取る。`FR.psiHat_zero_level`、`FR.psiHat_zero`、`FR.psiHat_separated` が添字 0 での一致、位置 0 の値、添字間の大小関係を示す。
- [IndexedExamples.lean](../IndexedExamples.lean) の `FR.FirstBlock.psiHat_mark` が位置 $`1+x`$ の式を、`FR.psiHat_next`、`FR.psiHat_next_pos`、`FR.psiHat_nested` が隣り合う二つの添字の計算を示す。
