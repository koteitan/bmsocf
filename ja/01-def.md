[← Back](../README.md) | [Chinese (Simplified)](../zh-hans/01-def.md) | [Chinese (Traditional)](../zh-hant/01-def.md) | [English](../en/01-def.md) | [Japanese](../ja/01-def.md) | [Korean](../ko/01-def.md)

# $`\lvert Z_2\rvert`$ の崩壊関数の定義

[概要](../README-ja.md) | [上界](02-upper.md) | [下界](03-lower.md)

## 1. 有限反映だけで進む木

### 図式と降下

自然数 $`h`$ を固定する。図式 $`D`$ は有限列 $`c_0 \lt \cdots \lt c_{w-1}`$ と、好きなだけ印を付けた辺 $`R_k(c_i,c_j)`$ からなる。印を許すのは $`i \lt j`$ かつ $`k \lt h`$ のときだけである。幅 $`w`$ は 0 でもよい。上界 $`B`$ を別に置き、すべての $`c_i \lt B`$ を仮定する。

使える推論は、順序と各 $`R_k`$ の推移律、$`R_k(x,y) \implies x \lt y`$、および次の有限反映である。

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

$`X`$ と $`Y`$ は有限列で、空や重複も許す。$`a \le Y_j`$ は記号の一致または狭義の不等式で示す。各コピーの全出力は同時に決まり、同じ要求の同じ位置は同じ記号を指す。特に最終行で上端が $`b`$ から $`a`$ に移る。層を一つ上げると、一つ下の層の上端への辺を保てる。

$`E \lt_h D`$ とは、$`D`$ の仮定から、ある $`B' \lt B`$ と、その下で $`E`$ のすべての列順序と印を実現するラベル列を導く有限の証明があることとする。幅が減る必要はない。

**例**　$`a \lt b \lt B`$ に $`R_0(a,b)`$ があれば、$`Y=(a)`$ を $`a`$ の下に写せる。最初は $`X`$ を空にし、次からは既に得た点を $`X`$ に入れる。これで任意個の点を $`a`$ の下に並べられる。$`B'=a`$ とすれば、幅 2 からどんな有限幅の無印図式にも降下できる。$`R_1(a,b)`$ もあれば、層 1 のコピーで $`R_0(Y'_0,a)`$ まで得られる。

### 符号の固定

厳密な規則と符号は [CertificateSyntax.lean](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateSyntax.lean) の標準自然数での解釈を使う。図式は $`(w,e)`$ で表す。$`e`$ は辺の印を読む Gödel の $`\beta`$ 関数の符号で、`Forward` を満たすものに限る。異なる $`e`$ が同じ辺を表しても区別する。辺の位置は $`p(k,p(i,j))`$、$`p(i,j)=(i+j)^2+i`$ で、値が 1 なら印がある。

降下は同ファイルの $`\operatorname{Accepted}(h,w,e,w',e')`$ とする。**木の辺には証明を付ける。** 具体的には、自然数 $`c`$ を $`(n,\mathrm{pf},\mathrm{labels},b)`$ と各行の規則番号・規則の引数の有限表に復号し、`Trace` と `Conclusion` を検査する。コピーは同ファイルの `Smaller` も満たすことを要求する。これを $`\operatorname{Check}_h(D,E,c)`$ と書く。

- 表や組の外側の符号には Mathlib の `Nat.pair` を右に入れ子にして使う。有限列は空列を 0、先頭 $`x`$ と残り $`\mathrm{xs}`$ を $`1 + \operatorname{Nat.pair}(x,\operatorname{code}(\mathrm{xs}))`$ とする。証明書全体は $`(n,\mathrm{pf},\mathrm{labels},b,\mathrm{rows})`$ の順に符号化する。$`\mathrm{rows}`$ は各行の数列を符号化した値の列である。各行は `Rule` の宣言順に 0 から番号を振り、数の引数を宣言順に並べる。要求は `Request` の 7 成分に展開する。長さの合わない表は棄却する。
- 検査は原始再帰的である。$`\beta`$ は全域の関数で、各行の値は一意に読める。`Seen` はそれ以前の行の探索である。列の全称条件は指定された幅の走査で済む。規則の引数は表から読む。標準自然数では $`E \lt_h D \iff \exists c\,\operatorname{Check}_h(D,E,c)`$ となる。右向きには有限個の行それぞれに証人を付ければよい。
- 標準自然数では [Checker.lean](../Checker.lean) の `verify_iff` が、数の検査 `verify` と `Check` の同値性を与える。非標準モデルでは [5 節](02-upper.md)の比較式に条件を付け、語を 1 文字読むごとに必要な `Accepted` が成立する場合に限って比較を使う。

### 整礎性の根拠

各 $`h`$ ごとに、任意の $`Z_2`$ のモデル内で、空でない図式の集合には $`\lt_h`$ の極小元がある。ここでは集合も有限性もモデルの内部で読む。次の二つが重要である。

1. [CertificateRank.initial](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateRank.lean) は、整列順序 $`W`$ と共通の上界を与える。その下で任意の前向きの $`h`$ 層図式が実現できる。ここで反映をもう 1 層使う。
2. `transfer` は $`D`$ の任意の実現と受理された証明から、同じ $`W`$ の真に小さい上界での $`E`$ の実現を与える。

図式の集合に対し、いずれかの図式を実現する上界を全部集める。内包公理でこの集合を作れる。最小の上界を達成する図式が極小元になる。最適な実現を無限回選ぶ必要はない。[Reflection.internalMinimum](../Reflection.lean) はこの議論を検査したものである。

## 2. 崩壊前の順序

### 有限反映の証明を付けた語

$`\mathcal D_h`$ を 1 節の $`h`$ 層図式の集合とする。図式と証明書を文字に変換するため、Mathlib の `Nat.pair` を $`\pi`$ と書く。これは 1 節で辺の位置を決めた $`p`$ とは別の関数である。

```math
\pi(i,j)=
\begin{cases}
j^2+i & (i \lt j), \cr
i^2+i+j & (j \le i),
\end{cases}
\qquad
\operatorname{code}((w,e))=\pi(w,e).
```

整列順序 $`X`$ に、すべての元より小さい空欄 $`\bot`$ を付け加えたものを $`X_\bot`$ とする。1 文字は $`(d,x)\in\mathbb N\times X_\bot`$ である。$`d`$ は図式や証明書の符号、$`x`$ は自由に書き込める値である。

$`T_h(X)`$ は空語 $`\varepsilon`$ と、次の条件を満たす長さ $`\ell\ge 1`$ の語 $`u=\langle(d_i,x_i)\rangle_{i\lt\ell}`$ の集合とする。ある図式列 $`D_0,\ldots,D_{\ell-1}\in\mathcal D_h`$ と証明書列 $`c_1,\ldots,c_{\ell-1}\in\mathbb N`$ が存在して、

```math
\begin{aligned}
d_0 &= \operatorname{code}(D_0), \cr
d_i &= \pi(\operatorname{code}(D_i),c_i)
    && (1 \le i \lt \ell), \cr
&\operatorname{Check}_h(D_{i-1},D_i,c_i)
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
\operatorname{need}(t)&=\sup\{\xi+1\mid \xi\in K(t)\}.
\end{aligned}
```

空集合の上限は 0 とする。例えば、書き込みが $`\bot,3,\omega`$ なら下限は $`\omega+1`$ である。$`K(t)\lt b`$ はすべての書き込みが $`b`$ 未満という意味で、$`\operatorname{need}(t)\le b`$ と同値である。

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
&\operatorname{need}(t)\le b \cr
&{}\land \forall s\in S_t(b)\;\bigl(\psi_{\mathrm{FR}}(s)\lt b\bigr)
\end{aligned}
\right\}
}
```

つまり、$`t`$ の書き込みをすべて超え、かつ $`b`$ 未満の値だけで書ける先行語の崩壊値もすべて超える、最小の $`b`$ を取る。右辺で参照するのは $`s\lt_F t`$ の値だけである。[FiniteReflection.lean](../FiniteReflection.lean) の `FR.psiFR` は、上の $`F(\Omega)`$ と $`\operatorname{need}`$ を [Collapse.lean](../Collapse.lean) の `Collapse.Data.psi` に与えたものである。

特に $`J_\omega`$ では支持が空で、すべての有限層の語が対象になる。冒頭の等式で使う値は次の通りである。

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
\alpha_t &= \operatorname{otp}\bigl(\{s\in F(\Omega)\mid s\lt_F t\},\lt_F\bigr), \cr
\widehat\psi_{\mathrm{FR}} &\colon \operatorname{otp}(F(\Omega))\to\Omega,
&\widehat\psi_{\mathrm{FR}}(\alpha_t)&=\psi_{\mathrm{FR}}(t).
\end{aligned}
```

最初の文字に任意の可算順序数を書けるので、既に $`\alpha_{J_0}\ge\Omega`$ である。一方、崩壊値は次に示すように常に可算である。

### 最小値の存在

$`t`$ を固定し、先行語の崩壊値が定まっているとする。定義の最小値は次の反復でも得られる。

```math
\begin{aligned}
b_0 &= \operatorname{need}(t), \cr
b_{n+1} &= \sup\{\psi(s)+1\mid s\in S_t(b_n)\}, \cr
\psi(t) &= \sup_{n\lt\omega} b_n.
\end{aligned}
```

実際、可算な $`b`$ に対し $`S_t(b)`$ は可算である。自然数と $`b`$ 未満の値と空欄からなる有限語しか使わないからである。よって各段とその上限 $`B=\sup_{n\lt\omega}b_n`$ は可算である。

$`s\in S_t(B)`$ とする。支持が有限なので $`\operatorname{need}(s)`$ は 0 または後続順序数である。従って $`\operatorname{need}(s)\le B`$ なら、ある $`n`$ で $`\operatorname{need}(s)\le b_n`$ となる。このとき $`\psi(s)\lt b_{n+1}\le B`$ なので、$`B`$ は定義の条件を満たす。逆に、条件を満たすどの $`b`$ に対しても帰納法で $`b_n\le b`$ が従う。よって $`B`$ が最小値である。

### 根の極限

根の支持は空なので $`\psi(J_h)\lt\psi(J_{h+1})\lt\psi(J_\omega)`$ である。逆に $`b=\sup_{h\lt\omega}\psi(J_h)`$ と置く。$`s\in S_{J_\omega}(b)`$ なら、十分大きい $`h`$ で同時に $`s\lt_F J_h`$ かつ $`K(s)\lt\psi(J_h)`$ になる。ゆえに $`\psi(s)\lt\psi(J_h)\lt b`$。$`b`$ は最終点の候補だから $`\psi(J_\omega)=b`$ を得る。

## 4. 有限の項による表記

### 小さな値

$`h`$ が 0 のとき、最初のデータ 0 と 1 はそれぞれ $`\operatorname{Nat.pair}(0,0)`$ と $`\operatorname{Nat.pair}(0,1)`$ で、どちらも幅 0 の図式である。証明を始める仮定がなく $`B' \lt B`$ が出せないので、どちらの語も延長できない。データ $`d`$ と書き込み $`x`$ を持つ 1 文字の語を、層数を省いて $`[d,x]`$ と書く。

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

項の値は、書き込まれた項をその値に置き換えた引数に $`\psi`$ を適用したものとする。比較の際は順序数を計算する必要がない。$`\operatorname{sub}(u)`$ は $`u`$ の各文字に直接書かれた項の集合とする。

```math
\begin{aligned}
P(u) \lt P(v) \iff {}&
\bigl(u \lt_F v \land \forall a \in \operatorname{sub}(u)\, (a \lt P(v))\bigr) \cr
&{}\lor \bigl(\exists b \in \operatorname{sub}(v)\, (P(u)=b \lor P(u) \lt b)\bigr).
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
\psi(J_h) \lt \operatorname{otp}(\mathrm{OT}_h) \le \psi(J_{h+1}).
```

左側は抜けがないことと根の項自身から出る。右側はすべての引数が $`J_{h+1}`$ より小さいことから、項の構造帰納法で出る。厳密に $`\psi(J_h)`$ 未満の初切片を得たい場合は、どの位置にも $`J_h`$ を許さず、すべての引数を $`J_h`$ 未満に制限すればよい。

## Lean による形式化

| ファイル | Lean で検査した内容 |
| --- | --- |
| [Collapse.lean](../Collapse.lean) | 有限支持の上限と可算性の条件を持つ一般の整列順序での $`\psi`$ の定義、閉包と最小性、比較式、単射性、抜けがないこと、根の極限、語の極小元 `kb_min`、項の整礎性の帰納法 `terms_wf` |
| [FiniteReflection.lean](../FiniteReflection.lean) | 証明書と降下の対応 `step_iff`、具体的な $`F(\Omega)`$ の整礎性 `head_wf`、崩壊関数 `psiFR`、根の極限 `limit`、[6 節](03-lower.md)の下界 `FR.lower` |
| [Terms.lean](../Terms.lean) | 有限項 $`\mathrm{OT}_h`$ と値の一意性、4 節の順序型の上下界 `root_lt_type` と `type_le_next`、全断片の上限 `sup_types`、各断片の埋め込みから上界を得る `upper_of_covered` |
| [Compare.lean](../Compare.lean) | 有限項の比較関数 `before` と、合法な項では比較結果が順序数の大小に一致すること `before_iff` |

## 既存の構成との関係

- [bms-wo-sigma-1 の Por.reflect](https://github.com/koteitan/bms-wo-sigma-1/blob/a5fd68e4825e7134bd5624f930d8243574a73b79/Por/Reflection.lean) は、内部の辺と低い層の上端述語を一つの有限図式として反映する。1 節ではそのうち正の情報を使った。重複のある $`Y`$ は、異なる点を昇順に並べて反映し、元の添字に戻せばよい。固定 $`h`$ での証明可能性には `z2_eq_bm4` の有限層の解釈を使った。二つの関係の外延が等しいという仮定はない。
- 崩壊の条件は [Freund, Π¹₁-Comprehension as a Well-Ordering Principle, 定義 1.2 と命題 2.6](https://arxiv.org/pdf/1809.06759) の Bachmann–Howard 型である。ここでの選択は、入力を有限反映の証明つき降下列にし、各文字に支持を置いた点にある。
- [新井氏の論文の定理 1.4](https://arxiv.org/pdf/2311.12459#page=2) と [oa-of-pi-n-collection-lean の対応表](https://github.com/koteitan/oa-of-pi-n-collection-lean/blob/04b889b95cc7d6f319b3175add67936b1acb0b2e/notes/00-paper-map.md) から、有限段階を外で固定し、その上限を取る形を参考にした。論文の同箇所では $`Z_2`$ に従属選択を含めている。本稿の理論は [Item1SchemaChallenge.Z2](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/SchemaChallenge.lean) に固定した。$`J_h`$ と新井氏の $`I_N`$ の対応、二つの $`\psi`$ の各段での一致は主張しない。

---

[概要](../README-ja.md) | [上界](02-upper.md) | [下界](03-lower.md)
