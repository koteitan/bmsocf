[← Back](../README.md) | [Chinese (Simplified)](../zh-hans/01-def.md) | [Chinese (Traditional)](../zh-hant/01-def.md) | [English](../en/01-def.md) | [Japanese](../ja/01-def.md) | [Korean](../ko/01-def.md)

# $`\lvert Z_2\rvert`$ の崩壊関数の定義

[概要](../README-ja.md) | [上界](02-upper.md) | [下界](03-lower.md)

## 1. 有限反映だけで進む木

### 図式と初期仮定

**図式の点と幅**　層の数 $`h`$ を固定する。$`h,w`$ は 0 以上の整数とする。左から順に並べた $`w`$ 個の相異なる記号 $`c_0,\ldots,c_{w-1}`$ を図式 $`D`$ の**点**と呼ぶ。点の集合を $`V_D`$ とし、その要素数を図式の**幅**と定義する。

```math
V_D=\{c_i\mid 0\le i\lt w\},\qquad
\mathrm{width}(D)=\lvert V_D\rvert=w.
```

幅が 0 なら $`V_D=\varnothing`$ である。後の有限反映で作るコピーは $`V_D`$ に含めない。

**上界**　図式 $`D`$ のすべての点より大きいものを表すために、新しい記号 $`B`$ を一つ導入する。これを $`D`$ の**上界**と呼ぶ。

```math
B\notin V_D,\qquad \forall i\lt w\ (c_i\lt B).
```

$`B`$ は幅に数えない。幅が 0 のときも $`B`$ は用意するが、$`c_i\lt B`$ という初期仮定は一つもない。

**初期辺**　点 $`c_i`$ が点 $`c_j`$ より左にあるような添字の対 $`(i,j)`$ をすべて集める。各層 $`k\lt h`$ について、この集合の任意の部分集合を $`A_k(D)`$ とする。空集合でもよい。

```math
A_k(D) \subseteq \{(i,j)\in\mathbb N^2 \mid i \lt j \lt w\}.
```

$`(i,j)\in A_k(D)`$ のとき、点 $`c_i`$ から点 $`c_j`$ へ層 $`k`$ の**初期辺**を引く。

$`x \mathrel{◁}_k y`$ は「層 $`k`$ で $`x`$ から $`y`$ へ辺がある」という命題を表す。この命題は、初期辺として仮定することも、後の推論規則で導くこともできる。

次の 3 規則で図式から初期仮定を読み出す。**横線の上に前提、下に結論を書く。**

```math
\frac{i \lt j \lt w}{c_i \lt c_j}
\qquad
\frac{i \lt w}{c_i \lt B}
\qquad
\frac{(i,j)\in A_k(D)}{c_i \mathrel{◁}_k c_j}
```

左から順に、次のことを表す。

1. **点の順序**　$`c_i`$ が $`c_j`$ より左にあれば、$`c_i \lt c_j`$ とする。2 点を結ぶ矢印がなくてもよい。
2. **上界**　図式のどの点 $`c_i`$ についても $`c_i \lt B`$ とする。
3. **初期辺**　層 $`k`$ に $`c_i`$ から $`c_j`$ への実線の矢印があれば、$`c_i \mathrel{◁}_k c_j`$ を初期仮定とする。

**例**　1 層、幅 3 で $`A_0(D)=\{(0,1),(1,2)\}`$ とする。初期辺は $`c_0 \mathrel{◁}_0 c_1`$ と $`c_1 \mathrel{◁}_0 c_2`$ の 2 本である。

![幅 3 の図式。左から順に並ぶ 3 点のうち、隣り合う点を層 0 の初期辺で結ぶ。](figures/diagram.svg)

薄い灰色の丸が図式の点で、右にあるほど大きい。実線の矢印は初期辺を表す。右端の縦線は上界 $`B`$ を表し、幅には数えない。図式からは証明の出発点となる仮定を読み取り、そこから結論を導く手順を証明図に書く。

例えば、左の規則で $`c_0 \lt c_2`$、中央の規則で $`c_2 \lt B`$、右の規則で $`c_0 \mathrel{◁}_0 c_1`$ を読み取れる。$`c_0`$ から $`c_2`$ へ直接向かう矢印はないので、$`c_0 \mathrel{◁}_0 c_2`$ は初期仮定に含まれない。

### 使える推論

この 3 種類の初期仮定から、以下の規則で新しい命題を導く。

#### 1. 推移律

```math
\frac{x \lt y \qquad y \lt z}{x \lt z}
\qquad
\frac{x \mathrel{◁}_k y \qquad y \mathrel{◁}_k z}{x \mathrel{◁}_k z}
```

上の例で、層 0 の 2 本の初期辺に推移律を使うと $`c_0 \mathrel{◁}_0 c_2`$ を得る。推論で得た辺を破線の矢印で描く。初期辺の集合は変わらず、$`(0,2)\notin A_0(D)`$ のままである。

![両端の点を結ぶ破線が、推移律で得た層 0 の辺。](figures/transitivity.svg)

#### 2. 辺から順序を得る規則

```math
\frac{x \mathrel{◁}_k y}{x \lt y}
```

#### 3. 有限反映

有限列 $`X=(X_i)_{i\lt p}`$ を固定したまま、有限列 $`Y=(Y_j)_{j\lt q}`$ をまとめて $`a`$ の下にコピーする。$`X`$ を**固定する**とは、反映の前後で各 $`X_i`$ に同じ点を使うことである。どちらの列にも空列や重複を許す。

##### 3.1. 共通の前提

層 $`n \lt h`$ で次の条件がそろったことを $`P=P_n(a,b;X,Y)`$ と書く。

```math
\frac{a \mathrel{◁}_n b \qquad
      (X_i \lt a)_{i\lt p} \qquad
      (a \le Y_j \lt b)_{j\lt q}}
     {P_n(a,b;X,Y)}
```

各列の点が添字の順に並んでいる必要はない。添字の範囲内のすべての成分について前提を示す。$`a \le Y_j`$ は記号の一致または $`a \lt Y_j`$ で示す。

**例**　$`X=(X_0,X_1,X_2)`$、$`Y=(Y_0,Y_1,Y_2)`$ とし、各列の点が次の順に並んでいるとする。

```math
X_0\lt X_1\lt X_2\lt a=Y_0\lt Y_1\lt Y_2\lt b.
```

![黄色の 3 点は a より左、青の 3 点は a 以上 b 未満にあり、a から b へ層 n の辺がある。](figures/premise.svg)

紫の矢印は $`a`$ から $`b`$ への層 $`n`$ の辺を表す。初期辺でも、すでに推論で得た辺でもよい。黄色の 3 点はすべて $`a`$ より左にあり、青の 3 点はすべて $`a`$ 以上 $`b`$ 未満なので、$`P_n(a,b;X,Y)`$ が成り立つ。

##### 3.2. コピーの構成

$`P`$ に対して $`Y`$ と同じ長さのコピー $`Y'=(Y'_j)_{j\lt q}`$ を一つ作る。各 $`X_i`$ はそのまま使い、$`Y`$ の各成分には添字ごとにコピーの点を対応させる。

```math
X_i\longmapsto X_i \quad (i\lt p),\qquad
Y_j\longmapsto Y'_j \quad (j\lt q).
```

**以下のすべての規則で、同じ $`P`$ には同じ $`Y'`$ を使う。**

##### 3.3. 推論規則

以下の 4 図では、3.1 の例と同じ $`X,Y`$ を使う。緑の点はコピーを表す。辺の保存を示す各図では、青の実線で元の辺を、緑の破線でその規則から得た辺を示す。

###### コピーの位置

```math
\frac{P}{Y'_j \lt a}
\qquad
\frac{P}{X_i \lt Y'_j}
```

![反映前後の点の位置。X の最後の点と a の間に 3 点のコピーが入る。](figures/copy-position.svg)

縦の点線で結んだ上下の点は同じ点である。緑の 3 点はすべて、黄色の右端の点 $`X_2`$ と $`a`$ の間に入る。例えば $`X_2\lt Y'_1\lt a`$ を得る。コピー同士の順序は、後述の「$`Y`$ の内部の順序と辺の保存」で得る。

###### $`X`$ からの辺の保存

```math
\frac{P \qquad X_i \mathrel{◁}_k Y_j}
     {X_i \mathrel{◁}_k Y'_j}
```

![黄色の中央の点から、青の中央の点へ実線、緑の中央の点へ破線が伸びる。](figures/prefix-edge.svg)

$`X_1\mathrel{◁}_k Y_1`$ から $`X_1\mathrel{◁}_k Y'_1`$ を得る。始点は同じ $`X_1`$ で、終点を $`Y_1`$ からそのコピー $`Y'_1`$ に移す。

###### $`Y`$ の内部の順序と辺の保存

```math
\frac{P \qquad Y_i \lt Y_j}
     {Y'_i \lt Y'_j}
\qquad
\frac{P \qquad Y_i \mathrel{◁}_k Y_j}
     {Y'_i \mathrel{◁}_k Y'_j}
```

![青の 3 点の並び順と、両端を結ぶ層 k の辺が、緑の 3 点にも保たれる。](figures/inside-edge.svg)

$`Y_0\lt Y_1\lt Y_2`$ から $`Y'_0\lt Y'_1\lt Y'_2`$ を得る。また、$`Y_0\mathrel{◁}_k Y_2`$ から $`Y'_0\mathrel{◁}_k Y'_2`$ を得る。今度は始点と終点の両方をコピーに移す。

###### 上端への辺の保存

上の規則の $`k`$ は任意の層である。上端を $`b`$ から $`a`$ に移す次の規則だけは、$`n`$ より低い層に限る。

```math
\frac{P \qquad Y_j \mathrel{◁}_m b \qquad m \lt n}
     {Y'_j \mathrel{◁}_m a}
```

![層 m が層 n より低いとき、青の右端の点から b への辺に対応して、緑の右端の点から a への辺を得る。](figures/boundary-edge.svg)

$`m\lt n`$ のとき、$`Y_2\mathrel{◁}_m b`$ から $`Y'_2\mathrel{◁}_m a`$ を得る。始点を $`Y_2`$ のコピーに移し、終点を $`b`$ から $`a`$ に移す。

**1 点だけをコピーする場合**　$`a \mathrel{◁}_1 b`$ と $`a \mathrel{◁}_0 b`$ を仮定し、$`n=1`$、$`X=()`$、$`Y=(a)`$ とする。規則 2 より $`a \lt b`$ なので、$`P=P_1(a,b;(),(a))`$ が成り立つ。$`Y_0=a`$ だから、次の二つの結論は同じ点 $`Y'_0`$ について成り立つ。

```math
\frac{P}{Y'_0 \lt a}
\qquad
\frac{P \qquad a \mathrel{◁}_0 b \qquad 0 \lt 1}
     {Y'_0 \mathrel{◁}_0 a}
```

### 図式の降下

図式 $`D`$ の初期仮定から始まる有限の証明を $`\Gamma=(\varphi_0,\ldots,\varphi_{N-1})`$ とする。各行は初期仮定の読み出しか、それより前の行を前提とする推論である。$`\Gamma\vdash\varphi`$ は $`\varphi`$ がこの証明に現れることを表す。

```math
\Gamma\vdash\varphi
\iff \exists t\lt N\ (\varphi_t=\varphi).
```

**降下元と降下先の幅**　同じ層数 $`h`$ の図式を $`D=(w,e)`$、$`E=(v,f)`$ と書く。第 1 成分が幅、第 2 成分が[初期辺の符号](#図式と証明の符号)である。

```math
\mathrm{width}(D)=\lvert V_D\rvert=w,\qquad \mathrm{width}(E)=\lvert V_E\rvert=v.
```

$`E`$ の点を左から順に $`c'_0,\ldots,c'_{v-1}`$ とし、各点 $`c'_i`$ にラベル $`z_i`$ を割り当てる。$`v=0`$ のときラベル列は空である。

**降下の条件**　$`E`$ の上界に割り当てるラベルを $`B'`$ とする。$`D`$ の上界 $`B`$ より真に小さい $`B'`$ の下に、$`E`$ の各点を順序と初期辺を保って置けるとき、$`E\lt_h D`$ と書く。すなわち、ある一つの証明 $`\Gamma`$ とラベル $`B',z_0,\ldots,z_{v-1}`$ が存在し、次をすべて満たすことをいう。

```math
\begin{aligned}
&\Gamma\vdash B'\lt B, \cr
&\Gamma\vdash z_i\lt B' && (i\lt v), \cr
&\Gamma\vdash z_i\lt z_j && (i\lt j\lt v), \cr
&\Gamma\vdash z_i\mathrel{◁}_k z_j
  && (k\lt h,\ (i,j)\in A_k(E)).
\end{aligned}
```

**降下の例**　2 層の図式 $`D`$ に $`x\lt a\lt d\lt b\lt B`$ の順に 4 点を置く。初期辺は、層 0 で隣り合う点を結ぶ 3 本と、層 1 の $`a\mathrel{◁}_1 b`$ とする。$`n=1`$、$`X=(x)`$、$`Y=(a,d)`$ とすれば、共通の前提 $`P=P_1(a,b;(x),(a,d))`$ が成り立つ。

![反映の前後。x を固定し、a と d のコピーを x と a の間に置く。元の 4 点と初期辺は残る。](figures/reflection.svg)

下段の緑の 2 点がコピーである。破線の 3 本は左から順に、$`X`$ からの辺、$`Y`$ の内部の辺、上端への辺を保存する規則で得られる。

```math
\frac{P \qquad x\mathrel{◁}_0 a}{x\mathrel{◁}_0 Y'_0}
\qquad
\frac{P \qquad a\mathrel{◁}_0 d}{Y'_0\mathrel{◁}_0 Y'_1}
\qquad
\frac{P \qquad d\mathrel{◁}_0 b \qquad 0\lt 1}{Y'_1\mathrel{◁}_0 a}
```

最後の辺では、$`0\lt 1`$ なので上端を $`b`$ から $`a`$ に移せる。

降下先 $`E`$ は 2 層、幅 3 で、$`A_0(E)=\{(0,1),(1,2)\}`$、$`A_1(E)=\varnothing`$ とする。

![上段の x とコピー 2 点に、下段の図式 E の 3 点を対応させる。上界を B から a に下げる。](figures/descent.svg)

縦の点線に沿って $`(z_0,z_1,z_2)=(x,Y'_0,Y'_1)`$、$`B'=a`$ と置く。上段の破線のうち左の 2 本が $`E`$ の初期辺に対応する。3 本すべてに規則 2 を使うと $`x\lt Y'_0\lt Y'_1\lt a`$ を得る。推移律と $`a\lt B`$ を合わせると降下の 4 条件がそろい、$`E\lt_2 D`$ が成り立つ。

**幅が増える例**　幅が減る必要はない。例えば、$`a\lt b\lt B`$ と $`a\mathrel{◁}_0 b`$ を初期仮定とし、$`Y=(a)`$ とする。$`X`$ を空列から始め、コピーのたびにそれまでに得た点をすべて $`X`$ に入れる。任意の $`v\ge 1`$ に対して

```math
z_0\lt\cdots\lt z_{v-1}\lt a\lt B
```

を導ける。$`v=0`$ のときは $`a\lt B`$ だけでよい。$`B'=a`$ とすれば、幅 2 の図式から初期辺のない任意の有限幅の図式に降下できる。

### 図式と証明の符号

次節で語を比較するため、図式と証明に付ける自然数を固定する。全単射 $`\pi\colon\mathbb N^2\to\mathbb N`$ と単射 $`p\colon\mathbb N^2\to\mathbb N`$ を次のように定める。

```math
\pi(i,j)=
\begin{cases}
j^2+i & (i \lt j), \cr
i^2+i+j & (j \le i),
\end{cases}
\qquad
p(i,j)=(i+j)^2+i.
```

$`\pi`$ は図式や証明を一つの数にまとめるのに使い、$`p`$ は証明の中で使う。有限列の成分は Gödel の $`\beta`$ 関数で読み出す。

```math
\beta(\pi(u,v),t)=u\bmod\bigl(1+(t+1)v\bigr).
```

図式 $`D=(w,e)`$ の幅を $`w`$、初期辺の符号を $`e`$ とする。$`k\lt h`$ に対して

```math
\begin{aligned}
A_k(D)&=\{(i,j)\mid i,j\lt w,\ \beta(e,p(k,p(i,j)))=1\}, \cr
\mathcal D_h
&=\{D=(w,e)\in\mathbb N^2\mid
  \forall k\lt h\ \forall(i,j)\in A_k(D)\ (i\lt j)\}, \cr
\mathrm{code}(D)&=\pi(w,e).
\end{aligned}
```

Gödel の $`\beta`$ 関数は任意の有限列を符号化できる。したがって初期辺をどのように選んでも、その選択を表す $`e`$ が存在する。すべての層で初期辺が同じでも、符号 $`e`$ が異なれば別の図式として扱う。

**木の辺には降下の証明を付ける。** $`D`$ から $`E`$ への降下を示す証明とラベルの符号全体を $`\mathcal C_h(D,E)`$ とする。符号の取り方は[付録](#降下の証明の符号化)で定める。

```math
E\lt_h D \iff \mathcal C_h(D,E)\ne\varnothing.
```

### 整礎性の根拠

固定した $`h`$ について、Goucher の有限図式の反映による次の二つの結果を使う。図式 $`D`$ を整列順序 $`(W,\lt_W)`$ に配置するとき、列順序と各層の初期辺を保てる上界の集合を $`U(D)`$ と書く。$`W`$ 上の層 $`k`$ の関係を $`\mathrel{◁}^{W}_k`$ とすると、

```math
b\in U(D) \iff b\in W\ \land
\exists(z_i)_{i\lt w}\in W^w
\begin{cases}
z_i\lt_W b & (i\lt w),\cr
z_i\lt_W z_j & (i\lt j\lt w),\cr
z_i\mathrel{◁}^{W}_k z_j & (k\lt h,\ (i,j)\in A_k(D)).
\end{cases}
```

このとき、次の 2 条件を同時に満たす $`W`$ と各層の関係が存在する。

```math
\begin{aligned}
&\exists b_0\in W\ \forall D\in\mathcal D_h\ (b_0\in U(D)), \cr
&E\lt_h D\ \land\ b\in U(D)
  \implies \exists b'\lt_W b\ (b'\in U(E)).
\end{aligned}
```

第 1 式はすべての図式に共通の上界を与える。第 2 式は、図式の降下に伴って実現の上界を下げられることを示す。

空でない $`S\subseteq\mathcal D_h`$ に対し、

```math
b_*=\min_{\lt_W}\{b\in W\mid \exists D\in S\ (b\in U(D))\}
```

と置く。$`D\in S`$ が $`b_*\in U(D)`$ を満たすとき、$`E\in S`$ かつ $`E\lt_h D`$ なら第 2 式が $`b_*`$ の最小性に反する。従って $`D`$ は $`S`$ の極小元である。この議論は [5 節](02-upper.md) で使う $`Z_2`$ の各モデルの内部でも成り立つ。

## 2. 崩壊前の順序

### 有限反映の証明を付けた語

整列順序 $`X`$ に、すべての元より小さい空欄 $`\bot`$ を付け加えたものを $`X_\bot`$ とする。1 文字は $`(d,x)\in\mathbb N\times X_\bot`$ である。$`d`$ は図式や証明書の符号、$`x`$ は自由に書き込める値である。

$`T_h(X)`$ は空語 $`\varepsilon`$ と、次の条件を満たす長さ $`\ell\ge 1`$ の語 $`u=\langle(d_i,x_i)\rangle_{i\lt\ell}`$ の集合とする。ある図式列 $`D_0,\ldots,D_{\ell-1}\in\mathcal D_h`$ と証明書列 $`c_1,\ldots,c_{\ell-1}\in\mathbb N`$ が存在して、

```math
\begin{aligned}
d_0 &= \mathrm{code}(D_0), \cr
d_i &= \pi(\mathrm{code}(D_i),c_i)
    && (1 \le i \lt \ell), \cr
&c_i\in\mathcal C_h(D_{i-1},D_i)
    && (1 \le i \lt \ell).
\end{aligned}
```

つまり最初の文字が出発点を指定し、以降の各文字が有限反映による降下を 1 回ずつ証明する。書き込み $`x_i`$ は証明の検査に影響しない。

### 語と根の順序

文字は $`d`$ を先に、同じなら $`x`$ を比較する辞書式順序で並べる。語には Kleene–Brouwer 順序を入れる。$`a::u`$ は文字 $`a`$ を語 $`u`$ の先頭に付けたものとする。

```math
\begin{aligned}
a::u &\lt_{\mathrm{KB}} \varepsilon, \cr
a::u \lt_{\mathrm{KB}} b::v
&\iff a \lt_{\mathrm{lex}} b
 \lor (a=b \land u \lt_{\mathrm{KB}} v).
\end{aligned}
```

空語より大きい語はない。特に語を真に延長すると順序は下がる。非空な語の集合から最小元を選ぶには、空語以外があれば最小の先頭文字を選び、その文字を持つ語の残りに同じ議論を適用する。最初の図式が決まると、以後は図式が真に降下するので、1 節の整礎性による帰納法が使える。空語だけならそれが最小である。

各 $`T_h(X)`$ を $`h`$ の昇順につなぎ、最後に最大元 $`J_\omega`$ を付ける。

```math
\begin{aligned}
F(X) &= \left(\sum_{h\lt\omega} T_h(X)\right)+\{J_\omega\},
& J_h &= (h,\varepsilon), \cr
(i,u)\lt_F(j,v) &\iff i\lt j\lor(i=j\land u\lt_{\mathrm{KB}}v),
& (i,u)&\lt_F J_\omega .
\end{aligned}
```

## 3. 崩壊関数

$`\Omega=\omega_1`$ を最小の非可算順序数とする。崩壊関数 $`\psi_{\mathrm{FR}}\colon F(\Omega)\to\Omega`$ の引数は、層数と語の組 $`(h,u)`$ または最大元 $`J_\omega`$ である。以下、$`\psi=\psi_{\mathrm{FR}}`$ と略す。

### 書き込みから決まる下限

引数 $`t`$ の**支持** $`K(t)`$ は、空欄を除いた書き込みの集合である。図式や証明書の符号は数えない。

```math
\begin{aligned}
K\bigl(h,\langle(d_i,x_i)\rangle_{i\lt\ell}\bigr)
  &= \{x_i\mid i\lt\ell,\ x_i\ne\bot\}, \cr
K(J_h)&=K(J_\omega)=\varnothing, \cr
\mathrm{need}(t)&=\sup\{\xi+1\mid \xi\in K(t)\}.
\end{aligned}
```

空集合の上限は 0 とする。例えば、書き込みが $`\bot,3,\omega`$ なら下限は $`\omega+1`$ である。$`K(t)\lt b`$ はすべての書き込みが $`b`$ 未満という意味で、$`\mathrm{need}(t)\le b`$ と同値である。

### 有限反映の木に沿った再帰

$`b\lt\Omega`$ に対し、$`T_i(b)`$ では空欄か $`b`$ 未満の順序数だけを書き込める。引数 $`t`$ より前にある語のうち、この制限を満たすものを $`S_t(b)`$ とする。

```math
\begin{aligned}
S_{(h,u)}(b)
  &= \{(i,v)\mid i\lt h,\ v\in T_i(b)\} \cr
  &\quad{}\cup\{(h,v)\mid v\in T_h(b),\ v\lt_{\mathrm{KB}}u\}, \cr
S_{J_\omega}(b)
  &= \{(i,v)\mid i\lt\omega,\ v\in T_i(b)\}.
\end{aligned}
```

**定義**　$`F(\Omega)`$ の順序に沿って、次の式で $`\psi_{\mathrm{FR}}(t)`$ を定める。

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

つまり、$`t`$ の書き込みをすべて超え、かつ $`b`$ 未満の値だけで書ける先行語の崩壊値もすべて超える、最小の $`b`$ を取る。右辺で参照するのは $`s\lt_F t`$ の値だけである。

特に $`J_\omega`$ では支持が空で、すべての有限層の語が対象になる。この点での崩壊値は次の通りである。

```math
\psi_{\mathrm{FR}}(J_\omega)
=\min\left\{b\lt\Omega \;\middle|\;
\forall h\lt\omega\ \forall u\in T_h(b)\;
\psi_{\mathrm{FR}}(h,u)\lt b
\right\}.
```

順序数そのものを引数とする書き方もできる。$`t`$ より前の部分の順序型を $`\alpha_t`$ とすれば、同じ関数は次のように表せる。

```math
\begin{aligned}
\alpha_t &= \mathrm{otp}\bigl(\{s\in F(\Omega)\mid s\lt_F t\},\lt_F\bigr), \cr
\widehat\psi_{\mathrm{FR}} &\colon \mathrm{otp}(F(\Omega))\to\Omega,
&\widehat\psi_{\mathrm{FR}}(\alpha_t)&=\psi_{\mathrm{FR}}(t).
\end{aligned}
```

最初の文字に任意の可算順序数を書けるので、既に $`\alpha_{J_0}\ge\Omega`$ である。一方、崩壊値は次に示すように常に可算である。

### 最小値の存在

$`t`$ を固定し、先行語の崩壊値が定まっているとする。定義の最小値は次の反復でも得られる。

```math
\begin{aligned}
b_0 &= \mathrm{need}(t), \cr
b_{n+1} &= \sup\{\psi(s)+1\mid s\in S_t(b_n)\}, \cr
\psi(t) &= \sup_{n\lt\omega} b_n.
\end{aligned}
```

実際、可算な $`b`$ に対し $`S_t(b)`$ は可算である。自然数と $`b`$ 未満の値と空欄からなる有限語しか使わないからである。よって各段とその上限 $`B=\sup_{n\lt\omega}b_n`$ は可算である。

$`s\in S_t(B)`$ とする。支持が有限なので $`\mathrm{need}(s)`$ は 0 または後続順序数である。従って $`\mathrm{need}(s)\le B`$ なら、ある $`n`$ で $`\mathrm{need}(s)\le b_n`$ となる。このとき $`\psi(s)\lt b_{n+1}\le B`$ なので、$`B`$ は定義の条件を満たす。逆に、条件を満たすどの $`b`$ に対しても帰納法で $`b_n\le b`$ が従う。よって $`B`$ が最小値である。

### 根の極限

根の支持は空なので $`\psi(J_h)\lt\psi(J_{h+1})\lt\psi(J_\omega)`$ である。逆に $`b=\sup_{h\lt\omega}\psi(J_h)`$ と置く。$`s\in S_{J_\omega}(b)`$ なら、十分大きい $`h`$ で同時に $`s\lt_F J_h`$ かつ $`K(s)\lt\psi(J_h)`$ になる。ゆえに $`\psi(s)\lt\psi(J_h)\lt b`$。$`b`$ は最終点の候補だから $`\psi(J_\omega)=b`$ を得る。

## 4. 有限の項による表記

### 小さな値

$`h`$ が 0 のとき、最初のデータ 0 と 1 はそれぞれ $`\pi(0,0)`$ と $`\pi(0,1)`$ で、どちらも幅 0 の図式である。証明を始める仮定がなく $`B' \lt B`$ が出せないので、どちらの語も延長できない。データ $`d`$ と書き込み $`x`$ を持つ 1 文字の語を、層数を省いて $`[d,x]`$ と書く。

```math
\begin{aligned}
\psi([0,\bot]) &= 0, \cr
\psi([0,x]) &= x+1 \qquad (x \lt \Omega), \cr
\psi([1,\bot]) &= \omega.
\end{aligned}
```

2 行目では $`x`$ 未満の $`y`$ に対する値が既に $`y+1`$ だとすると、$`x+1`$ が最小の候補になる。3 行目を 3 節の反復で確かめる。$`t=[1,\bot]`$ とすると、$`t`$ に先行するのはデータ 0 の語だけである。空欄は $`b=0`$ のときも使える。

```math
\begin{aligned}
S_t(b) &= \{[0,\bot]\}\cup\{[0,x]\mid x\lt b\}, \cr
b_0 &= 0, \cr
b_{n+1} &= \sup\bigl(\{1\}\cup\{x+2\mid x\lt b_n\}\bigr).
\end{aligned}
```

従って $`b_n=n`$ となり、$`\psi([1,\bot])=\sup_{n\lt\omega}n=\omega`$ を得る。

### 項と比較

$`P(u)`$ を一つの項とする。$`u`$ は $`h`$ と合法な語の組で、各文字に書けるものは空欄または既に作った項である。空語も使う。最終点 $`J_\omega`$ は項に入れない。以下では $`h`$ を固定した断片 $`\mathrm{OT}_h`$ で、**入れ子の中も含めて** 使う層数を 0 から $`h`$ までに制限する。

$`u=(i,\langle(d_j,a_j)\rangle_{j\lt\ell})`$ とする。空欄はそのまま残し、項の書き込みをその値に置き換えてから崩壊させる。

```math
\begin{aligned}
V(\bot)&=\bot,\cr
V(P(u))&=\psi\bigl(i,\langle(d_j,V(a_j))\rangle_{j\lt\ell}\bigr),\cr
\mathrm{sub}(u)&=\{a_j\mid j\lt\ell,\ a_j\ne\bot\}.
\end{aligned}
```

$`V(P(u))\lt V(P(v))`$ を $`P(u)\lt P(v)`$ と略す。比較には次の再帰式を使える。

```math
\begin{aligned}
P(u) \lt P(v) \iff {}&
\bigl(u \lt_F v \land \forall a \in \mathrm{sub}(u)\, (a \lt P(v))\bigr) \cr
&{}\lor \bigl(\exists b \in \mathrm{sub}(v)\, (P(u)=b \lor P(u) \lt b)\bigr).
\end{aligned}
```

$`\lt_F`$ は 2 節の比較で、書き込み同士の比較にはこの規則を再帰的に使う。等号は構文の一致で判定する。いずれの再帰でも比較する 2 項の合計サイズが減る。

**正しさ**　意味上の引数 $`s`$ と $`t`$ について、右辺の第 1 条件なら閉包条件から $`\psi(s) \lt \psi(t)`$。第 2 条件でも書き込まれた値は $`\psi(t)`$ より小さい。逆に $`\psi(s) \lt \psi(t)`$ とする。$`s \lt t`$ なら $`K(s) \lt \psi(s) \lt \psi(t)`$ である。$`t \lt s`$ なら $`K(t) \lt \psi(s)`$ は閉包条件に反するので、第 2 条件になる。また $`s \lt t`$ で両者が同じ値なら、閉包条件により矛盾する。ゆえに $`\psi`$ は単射である。項への適用は合計サイズによる帰納法で、等号の正しさと同時に従う。

**抜けがないこと**　$`a \lt \psi(J_h)`$ とする。

```math
s \le J_h,\qquad K(s) \lt a,\qquad a \le \psi(s)
```

を満たす最初の $`s`$ を選ぶ。根自身が候補なので存在する。$`s`$ の最小性から、$`a`$ は $`s`$ の崩壊条件を満たす。よって $`\psi(s) = a`$ で、$`s \lt J_h`$ である。支持の各値は $`a`$ 未満だから、$`a`$ に関する帰納法でそれらを項に直せる。

**断片の上端**　$`P(J_h)`$ 自体を文字に書けば値は $`\psi(J_h)`$ を超える。そこで $`\mathrm{OT}_h`$ 全体には次の評価を使う。

```math
\psi(J_h) \lt \mathrm{otp}(\mathrm{OT}_h) \le \psi(J_{h+1}).
```

左側は抜けがないことと根の項自身から出る。右側はすべての引数が $`J_{h+1}`$ より小さいことから、項の構造帰納法で出る。厳密に $`\psi(J_h)`$ 未満の初切片を得たい場合は、どの位置にも $`J_h`$ を許さず、すべての引数を $`J_h`$ 未満に制限すればよい。

## 付録

### 降下の証明の符号化

1 節の $`\mathcal C_h(D,E)`$ を具体的に定める。点を表す自然数は記号の番号である。番号の大小と、証明の中で導く点の順序を区別する。

### 点と命題

上界 $`B`$ の番号を 0、点 $`c_i`$ の番号を $`1+p(0,i)`$ とする。以下、点とその番号を同じ文字で書く。有限反映の 1 回の要求を

```math
r=(n,a,b,u,v,f,g),\qquad
X_i=\beta(f,i)\ (i\lt u),\qquad
Y_j=\beta(g,j)\ (j\lt v)
```

とする。$`u,v`$ はそれぞれ $`X,Y`$ の長さである。要求の番号 $`q_r`$ とコピーの各点の番号を次で定める。

```math
\begin{aligned}
q_r &= p(n,p(a,p(b,p(p(u,f),p(v,g))))), \cr
Y'_j &= 1+p(1,p(q_r,j)) \qquad (j\lt v).
\end{aligned}
```

同じ要求とは、列の符号 $`f,g`$ も含めた 7 成分が一致することをいう。要求を使うには、各 $`j\lt v`$ について次の**番号の大小**の条件も課す。

```math
\max\bigl(\{a,b\}\cup\{X_i\mid i\lt u\}\cup\{Y_i\mid i\lt v\}\bigr)
\lt Y'_j.
```

例えば、番号としては $`a`$ より大きい $`Y'_j`$ に対し、点の順序では $`Y'_j\lt a`$ を導く。

順序と層ごとの辺を $`\prec_s`$ にまとめる。$`P_r`$ は要求 $`r`$ に対する 1 節の共通の前提を表す。命題 $`\varphi`$ の番号を $`[\varphi]`$ と書く。

```math
\begin{aligned}
x\prec_0 y &\iff x\lt y, \cr
x\prec_{k+1} y &\iff x\mathrel{◁}_k y, \cr
[x\prec_s y] &= p(0,p(s,p(x,y))), \cr
[P_r] &= p(1,q_r).
\end{aligned}
```

### 推論の記録

証明の第 $`t`$ 行に、その結論 $`\varphi_t`$ と、使った規則と引数を示す有限列 $`L_t`$ を記録する。表中の $`r`$ は 7 成分を順に並べたものを表す。右欄で必要な命題は第 $`t`$ 行より前に現れていなければならない。添字はそれぞれの列の範囲に限る。

| $`L_t`$ | $`\varphi_t`$ | 必要な条件または先行する行 |
| --- | --- | --- |
| $`(0,i,j)`$ | $`c_i\lt c_j`$ | $`i\lt j\lt w`$ |
| $`(1,i)`$ | $`c_i\lt B`$ | $`i\lt w`$ |
| $`(2,k,i,j)`$ | $`c_i\mathrel{◁}_k c_j`$ | $`(i,j)\in A_k(D)`$ |
| $`(3,s,x,y,z)`$ | $`x\prec_s z`$ | $`x\prec_s y,\ y\prec_s z`$ |
| $`(4,k,x,y)`$ | $`x\lt y`$ | $`x\mathrel{◁}_k y`$ |
| $`(5,r)`$ | $`P_r`$ | $`a\mathrel{◁}_n b`$、全成分の位置条件、番号の条件 |
| $`(6,r,i,j,X_i)`$ | $`X_i\lt Y'_j`$ | $`P_r`$ |
| $`(7,r,j)`$ | $`Y'_j\lt a`$ | $`P_r`$ |
| $`(8,r,i,j,X_i,Y_j,k)`$ | $`X_i\mathrel{◁}_k Y'_j`$ | $`P_r,\ X_i\mathrel{◁}_k Y_j`$ |
| $`(9,r,i,j,Y_i,Y_j,s)`$ | $`Y'_i\prec_s Y'_j`$ | $`P_r,\ Y_i\prec_s Y_j`$ |
| $`(10,r,j,Y_j,m)`$ | $`Y'_j\mathrel{◁}_m a`$ | $`P_r,\ Y_j\mathrel{◁}_m b,\ m\lt n`$ |

### 証明全体の符号

有限列の符号を $`\lambda`$ とする。$`x::L`$ は $`L`$ の先頭に $`x`$ を加えた列である。

```math
\lambda(())=0,\qquad
\lambda(x::L)=1+\pi(x,\lambda(L)).
```

$`N`$ 行の証明の結論を数 $`d`$ に、降下先 $`E`$ の各点のラベルを数 $`l`$ に記録する。ここでは $`w'=\mathrm{width}(E)`$ と書く。

```math
\begin{aligned}
\beta(d,t)&=[\varphi_t] && (t\lt N), \cr
\beta(l,i)&=z_i && (i\lt w'), \cr
T&=\lambda\bigl((\lambda(L_t))_{t\lt N}\bigr), \cr
c&=\pi(N,\pi(d,\pi(l,\pi(B',T)))).
\end{aligned}
```

$`\mathcal C_h(D,E)`$ は、各行が上表の条件を満たし、かつ $`\Gamma=(\varphi_t)_{t\lt N}`$ と $`B',(z_i)_{i\lt w'}`$ が 1 節の降下の 4 条件を満たすときに得られる、すべての $`c`$ の集合である。行数や引数の個数が合わない符号は除く。

先行する行に命題 $`\varphi`$ があるかどうかは $`\exists i\lt t\ (\beta(d,i)=[\varphi])`$ で判定できる。各規則の引数は $`L_t`$ に含まれ、列の全成分にわたる検査も長さで限られる。従って $`c\in\mathcal C_h(D,E)`$ は原始再帰的に判定できる。

---

[概要](../README-ja.md) | [上界](02-upper.md) | [下界](03-lower.md)
