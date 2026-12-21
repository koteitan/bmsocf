# BMS の有限反映から作る順序数崩壊関数

次の等式を提案する。ここで FR は有限反映 (finite reflection) を表す。

```math
\lvert Z_2\rvert
= \psi_{\mathrm{FR}}(J_\omega)
= \sup_{h \lt \omega} \psi_{\mathrm{FR}}(J_h).
```

$`J_h`$ は $`h`$ 層の有限図式を反映させる木の根である。木を作るときに BMS の行列や展開規則は使わない。木の各点に可算順序数を自由に書き込んで大きな整列順序を作る。その順序を、書き込んだ値を参照しながら可算順序数に崩す。

以下は **紙上の証明案** である。定義は 1–3 節で完結する。4 節で比較を計算可能にし、5–6 節で両方向の評価を与える。Lean で検査した部分は 7 節に記す。等式全体を Lean で検査した段階には達していない。

ここでの $`\lvert Z_2\rvert`$ は [Z2BM4.Presentation と z2Ordinal](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Comparison.lean) に従う。自然数上の再帰的な線形順序で、比較が算術式で与えられ、最小元原理に二階算術の Hilbert 証明があるものの順序型の上限である。下界には同プロジェクトの [z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Equality.lean) を使う。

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

- 表や組の外側の符号には Mathlib の `Nat.pair` を右に入れ子にして使う。有限列は空列を 0、先頭 $`x`$ と残り $`\mathrm{xs}`$ を $`1 + \operatorname{Nat.pair}(x,\operatorname{code}(\mathrm{xs}))`$ とする。各行は `Rule` の宣言順に 0 から番号を振り、数の引数を宣言順に並べる。要求は `Request` の 7 成分に展開する。長さの合わない表は棄却する。
- 検査は原始再帰的である。$`\beta`$ は全域の関数で、各行の値は一意に読める。`Seen` はそれ以前の行の探索である。列の全称条件は指定された幅の走査で済む。規則の引数は表から読む。標準自然数では $`E \lt_h D \iff \exists c\,\operatorname{Check}_h(D,E,c)`$ となる。右向きには有限個の行それぞれに証人を付ければよい。
- モデル内の算術式では $`\operatorname{Check}_h`$ に `Accepted` 自体も連言する。標準自然数での判定結果は変わらず、非標準モデルでも直ちに [transfer](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateTraceSound.lean) が使える。証明を探し続ける手続きは比較に含まれない。

### 整礎性の根拠

各 $`h`$ ごとに、任意の $`Z_2`$ のモデル内で、空でない図式の集合には $`\lt_h`$ の極小元がある。ここでは集合も有限性もモデルの内部で読む。次の二つが重要である。

1. [CertificateRank.initial](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateRank.lean) は、整列順序 $`W`$ と共通の上界を与える。その下で任意の前向きの $`h`$ 層図式が実現できる。ここで反映をもう 1 層使う。
2. `transfer` は $`D`$ の任意の実現と受理された証明から、同じ $`W`$ の真に小さい上界での $`E`$ の実現を与える。

図式の集合に対し、いずれかの図式を実現する上界を全部集める。内包公理でこの集合を作れる。最小の上界を達成する図式が極小元になる。最適な実現を無限回選ぶ必要はない。[Reflection.internalMinimum](Reflection.lean) はこの議論を検査したものである。

## 2. 崩壊前の順序

整列順序 $`X`$ を取る。文字は自然数のデータと、空欄 $`\bot`$ または $`X`$ の元一つを組にしたものとする。データを先に比較し、同じなら $`\bot \lt x\quad(x \in X)`$ の順で比較する。

$`T_h(X)`$ の元は次の有限語である。

- 空語を含む。これが根 $`J_h`$ である。
- 最初の文字のデータは任意の $`h`$ 層図式 $`D`$ の符号 $`\operatorname{Nat.pair}(w,e)`$ である。
- 以降、直前の図式を $`D`$ とすると、次の文字のデータは $`\operatorname{Nat.pair}(\operatorname{code}(E),c)`$ で、$`\operatorname{Check}_h(D,E,c)`$ が成立する。
- 各文字の空欄または $`X`$ の値は自由に選べる。証明の検査には影響しない。

語は Kleene–Brouwer 順序で比較する。真の延長は元の語より小さく、それ以外は最初に違う文字で決める。文字の一致は構文で判定する。これは整列順序になる。実際、非空な語の集合で空語以外があれば、現れる最小の先頭文字を選び、その文字を持つ語の残りに同じ議論を行う。次の図式は必ず降下するので、1 節の整礎性による帰納法が使える。空語だけならそれが最小である。極小元の存在だけを求める場合は、文字の比較も極小元を持つ関係で十分である。

```math
F(X) = \left(\sum_{h \lt \omega} T_h(X)\right) + \{J_\omega\}.
```

和では $`h`$ の小さい成分が先に来る。$`K(t)`$ を語に書き込まれた $`X`$ の元の有限集合とする。各根と最後の点では空集合である。

## 3. 崩壊関数

$`\Omega = \omega_1`$（最小の非可算順序数）とし、$`F(\Omega)`$ に沿った整礎再帰で定める。$`K(t) \lt b`$ は全要素が $`b`$ 未満の意味である。

```math
\psi_{\mathrm{FR}}(t)
= \min \left\{ b \lt \Omega \;\middle|\;
\begin{aligned}
& K(t) \lt b \ \land \cr
& \forall s \lt t\,\bigl(K(s) \lt b \implies \psi_{\mathrm{FR}}(s) \lt b\bigr)
\end{aligned}
\right\}.
```

引数を順序数で書きたいときは、$`t`$ を $`F(\Omega)`$ における位置で同一視する。たとえば最初の文字に任意の可算順序数を入れられるため、既に $`J_0`$ の位置は $`\Omega`$ 以上である。

**存在**　$`\operatorname{need}(t) = \sup \{x+1 \mid x \in K(t)\}`$ とする。空なら 0 である。$`b_0 = \operatorname{need}(t)`$ から始める。

```math
b_{n+1} = \sup \{ \psi_{\mathrm{FR}}(s)+1 \mid s \lt t,\ \operatorname{need}(s) \le b_n \}.
```

可算な $`b`$ に対し $`\operatorname{need}(s) \le b`$ の語は可算個しかない。自然数と $`b`$ 未満の値から作る有限語だからである。よって各段とその上限 $`B`$ は可算である。$`\operatorname{need}(s) \le B`$ なら、$`\operatorname{need}`$ は 0 または後続順序数なので、どこかの段で $`\operatorname{need}(s) \le b_n`$ となる。したがって $`B`$ は条件を満たす。任意の候補は帰納的に各段以上なので $`B`$ が最小値である。

**根の極限**　以下 $`\psi`$ は $`\psi_{\mathrm{FR}}`$ を表す。根の支持は空なので $`\psi(J_h) \lt \psi(J_{h+1}) \lt \psi(J_\omega)`$ である。逆に $`b = \sup_{h \lt \omega} \psi(J_h)`$ と置く。$`s \lt J_\omega`$ かつ $`K(s) \lt b`$ なら、十分大きい $`h`$ で同時に $`s \lt J_h`$ かつ $`K(s) \lt \psi(J_h)`$ になる。ゆえに $`\psi(s) \lt \psi(J_h) \lt b`$。$`b`$ は最終点の候補だから $`\psi(J_\omega) = b`$ を得る。

## 4. 有限の項による表記

### 小さな値

$`h`$ が 0 のとき、最初のデータ 0 と 1 はそれぞれ $`\operatorname{Nat.pair}(0,0)`$ と $`\operatorname{Nat.pair}(0,1)`$ で、どちらも幅 0 の図式である。証明を始める仮定がなく $`B' \lt B`$ が出せないので、どちらの語も延長できない。データ $`d`$ と書き込み $`x`$ を持つ 1 文字の語を $`[d,x]`$ と書く。

```math
\begin{aligned}
\psi([0,\bot]) &= 0, \cr
\psi([0,x]) &= x+1 \qquad (x \lt \Omega), \cr
\psi([1,\bot]) &= \omega.
\end{aligned}
```

2 行目では $`x`$ 未満の $`y`$ に対する値が既に $`y+1`$ だとすると、$`x+1`$ が最小の候補になる。3 行目では、0 を含み、後続を取る操作で閉じた最小の順序数を求めている。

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

## 5. 上界を与える証明案

**外で $`h`$ を一つ固定する。** その $`\mathrm{OT}_h`$ の最小元原理が二階算術で証明できることを示す。全 $`h`$ について同時に理論内で証明するという主張は使わない。

任意の Henkin モデル、すなわち集合変数の範囲が内包公理を満たすモデルの中で議論する。合法な有限項、比較、部分項、語の符号はすべて数で扱える。集合への言及は以下の整礎性の証明にのみ現れる。比較の線形性は標準モデルで 4 節から得ており、モデル内では極小元の存在だけを示せばよい。

1. 比較を $`R`$ と書く。$`A`$ を「どの $`R`$ 帰納的集合にも入る項」の集合とする。集合 $`U`$ が $`R`$ 帰納的とは、$`x`$ より小さい項がすべて $`U`$ に入れば $`x`$ も入ることである。$`A`$ は全内包で存在する。$`A`$ 自身が帰納的であり、$`\{x \mid \forall y\,(y \mathrel{R} x \implies y \in A)\}`$ も帰納的なので、$`A`$ は下に閉じる。$`A`$ 上で $`R`$ は整礎である。実際、極小元のない非空部分集合があれば、その補集合が帰納的になって矛盾する。
2. 直接の部分項が全部 $`A`$ に入る項に制限すると、引数の比較 $`\lt_F`$ は整礎である。文字の比較は自然数と空欄つきの $`A`$ の辞書式順序である。1 節の極小元原理と 2 節の語の議論を各層数に適用し、最後に有限和を取る。語の議論は「この図式から始まる残りの語の非空集合には極小元がある」という性質への整礎帰納法である。反例の図式集合も内包で作れる。
3. その制限上で $`\lt_F`$ による帰納法を行い、$`y=P(v)`$ が $`A`$ に入ることを示す。すべての $`x \mathrel{R} y`$ が $`A`$ に入ればよい。ここで $`x`$ の構文サイズによる内側の帰納法を用いる。比較式の第 2 条件なら、$`x`$ は $`y`$ の直接の部分項か、その先行項なので $`A`$ に入る。第 1 条件なら、$`x`$ の直接の部分項はすべて $`y`$ より小さい。内側の帰納法でそれらは $`A`$ に入る。従って $`x`$ も制限に属し、外側の帰納法で $`A`$ に入る。
4. あとは項のサイズの帰納法により全項が $`A`$ に入る。この議論は外から見て非標準の大きさの項にも適用できる。

比較を自然数全体に拡張するには、非項の符号を先頭に自然数順で並べ、その後ろに項を置けばよい。符号は一意に復号・再符号化できるものを使い、項は有限木の前置記法で符号化する。判定と比較の再帰はサイズで制限できる。1 節の算術式のガードを含めても、標準自然数では再帰的な比較である。モデル内での再帰計算は、部分項対の比較表をサイズ順に作り、各行で比較式を満たすようにする。真偽が算術式で決まる各行の存在と一意性は数の帰納法で従う。

従って各 $`h`$ で、この自然数上の算術式の最小元原理は全モデルで成り立つ。二ソート一階論理の完全性により Hilbert 証明がある。ここまでを合わせると

```math
\begin{aligned}
\psi(J_h) &\lt \operatorname{otp}(\mathrm{OT}_h) \le \lvert Z_2\rvert, \cr
\psi(J_\omega) &\le \lvert Z_2\rvert.
\end{aligned}
```

## 6. BMS による下界

ここで初めて BM4 の展開を使う。Koteitan「バシク行列の数式的定義」の親を反復して得る先祖関係を印にする。巨大数を定める活性化関数は使わず、任意の自然数での真の展開を扱う。順序型の比較はゼロ行を除いた [GeneratedArray](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation/BMS/WellFoundedness.lean) と `GeneratedStrictDescent` 上で行う。

$`h`$ 行以下の行列 $`M`$ を、その列順序と各層の先祖の印からなる図式 $`D_h(M)`$ に送る。行数は展開で増えない。[expansionAccepted](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/StandardCertificate.lean) によって、真の展開 1 回ごとに

```math
D_h(M[n]) \lt_h D_h(M)
```

の証明がある。ここで使う反映が 1 節の同時コピーである。悪い部分の各列を別々に反映すると列間の辺の保存が保証されない。

$`\rho_h(D) = \sup \{\rho_h(E)+1 \mid E \lt_h D\}`$ と置く。生成行列 $`M`$ の BM4 での位置を $`\operatorname{pos}(M)`$ とすると

```math
\operatorname{pos}(M) \le \rho_h(D_h(M)).
```

実際、$`M`$ より小さい行列は有限回の真の展開で得られる。従ってその図式のランクは真に小さい。$`M`$ に関する整礎帰納法で従う。

一方、$`D`$ で終わり、全欄が空の任意の合法な語 $`t`$ に対し $`\rho_h(D) \le \psi(t)`$ である。任意の $`E \lt_h D`$ に対し証明を一つ付けて語を延長できる。延長語は $`t`$ より小さく支持が空なので、崩壊値も真に小さくなる。これで $`D`$ に関する整礎帰納法が使える。特に $`D`$ だけの語は根より小さい。$`h`$ 層図式の集合を $`\mathcal D_h`$ と書くと、次の評価が得られる。

```math
\begin{aligned}
\lvert Z_2\rvert &= \operatorname{otp}(\mathrm{BM4}) \cr
&\le \sup_{h \lt \omega}\ \sup_{D \in \mathcal D_h} \bigl(\rho_h(D)+1\bigr) \cr
&\le \sup_{h \lt \omega} \psi(J_h) \cr
&= \psi(J_\omega).
\end{aligned}
```

5 節と合わせると冒頭の等式が得られる。途中に現れた図式ランクの上限も同じ値になる。特定の行列の位置と特定の語の崩壊値とが一致するとは限らない。

## 7. 検査した範囲

| ファイル | Lean で検査した内容 |
| --- | --- |
| [Reflection.lean](Reflection.lean) | 標準モデルの全図式での整礎性 `step_wf`、任意のモデル内の極小元 `internalMinimum`、BM4 の位置の評価 `position_le`、$`\mathrm{z2Ordinal} \le \mathrm{height}`$ を示す `lower`、語の値でランクを抑える十分条件 `pathBound` |
| [Collapse.lean](Collapse.lean) | 有限支持の上限と可算性の条件を持つ一般の整列順序での $`\psi`$ の定義、閉包と最小性、比較式、単射性、抜けがないこと、根の極限、語の極小元 `kb_min`、項の整礎性の帰納法 `terms_wf` |

`Reflection.height` は 6 節の図式ランクの上限である。`Collapse.Data.psi` は 3 節の一般形である。これらの間をつなぐ具体的な語と項の実装、5 節の議論のモデル内での形式化、算術式と Hilbert 証明の構築、最終等式は未形式化である。`terms_wf` はメタ理論上の帰納法の検査であり、それ自体から二階算術での証明可能性は出ない。

### 再検査

[apgoucher/z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0) の上記リビジョンを隣のディレクトリに置き、同プロジェクトをビルドしておく。検査には同プロジェクトの Lean 4.33.0-rc1 と Mathlib を使った。このディレクトリから次を実行する。

```sh
leanman check -C ../z2_eq_bm4 Collapse.lean
leanman check -C ../z2_eq_bm4 Reflection.lean
```

## 8. 既存の構成との関係

- [bms-wo-sigma-1 の Por.reflect](https://github.com/koteitan/bms-wo-sigma-1/blob/a5fd68e4825e7134bd5624f930d8243574a73b79/Por/Reflection.lean) は、内部の辺と低い層の上端述語を一つの有限図式として反映する。1 節ではそのうち正の情報を使った。重複のある $`Y`$ は、異なる点を昇順に並べて反映し、元の添字に戻せばよい。固定 $`h`$ での証明可能性には `z2_eq_bm4` の有限層の解釈を使った。二つの関係の外延が等しいという仮定はない。
- 崩壊の条件は [Freund, Π¹₁-Comprehension as a Well-Ordering Principle, 定義 1.2 と命題 2.6](https://arxiv.org/pdf/1809.06759) の Bachmann–Howard 型である。ここでの選択は、入力を有限反映の証明つき降下列にし、各文字に支持を置いた点にある。
- [新井氏の論文の定理 1.4](https://arxiv.org/pdf/2311.12459#page=2) と [oa-of-pi-n-collection-lean の対応表](https://github.com/koteitan/oa-of-pi-n-collection-lean/blob/04b889b95cc7d6f319b3175add67936b1acb0b2e/notes/00-paper-map.md) から、有限段階を外で固定し、その上限を取る形を参考にした。論文の同箇所では $`Z_2`$ に従属選択を含めている。本稿の理論は [Item1SchemaChallenge.Z2](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/SchemaChallenge.lean) に固定した。$`J_h`$ と新井氏の $`I_N`$ の対応、二つの $`\psi`$ の各段での一致は主張しない。
