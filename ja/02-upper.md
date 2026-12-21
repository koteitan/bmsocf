[← Back](../README.md) | [Chinese (Simplified)](../zh-hans/02-upper.md) | [Chinese (Traditional)](../zh-hant/02-upper.md) | [English](../en/02-upper.md) | [Japanese](../ja/02-upper.md) | [Korean](../ko/02-upper.md)

# 5. 上界 — $`\psi_{\mathrm{FR}}(J_\omega) \le \lvert Z_2\rvert`$

[概要](../README-ja.md) | [有限反映と崩壊関数の定義](01-def.md) | [下界](03-lower.md)

高さの上限 $`h`$ を外で一つ固定する。有限項 $`\mathrm{OT}_h`$ を自然数上の再帰的な線形順序に埋め込み、その順序の最小元原理に $`Z_2`$ の Hilbert 証明を与える。各 $`h`$ に別々の証明を作る。

## 標準自然数上の符号と比較

$`\pi`$ を Mathlib の `Nat.pair` とする。項の符号を $`E`$、語の符号を $`Q`$、空欄または項の符号を $`A`$ と書く。

```math
\begin{aligned}
E(P(i,u)) &= 1 + \pi(i,Q(u)), \cr
Q([]) &= 0, \cr
Q((n,a)::u) &= 1 + \pi(n,\pi(A(a),Q(u))), \cr
A(\bot) &= 0, \qquad A(t)=E(t).
\end{aligned}
```

$`E`$ は単射であり、合法な項の符号はちょうど `Codes.Active h` を満たす数である。項の比較、語の比較、語の全書き込みがある項より小さいかの検査を同時に行う。どの再帰呼出しでも入力の二つの符号の和が減る。そこで和の小さい順に計算した表を参照できる。[1 節](01-def.md)の証明書検査を含め、合法性と比較は原始再帰的である。

合法な項以外の数を先頭に自然数順で置き、その後に合法な項の符号を [4 節](01-def.md)の順序で並べる。この比較を $`R_h`$ とする。空欄を表す 0 はどの合法な項よりも小さい。語の途中では、残りの語に直前の図式の符号も添える。先頭か途中かで同じ数の読み方が変わるためである。

## 算術式に付ける条件

原始再帰的な関数と関係を算術式で表す。任意のモデルで関数の出力を一つに定めるため、出力候補があれば最小のものを選び、なければ 0 とする。標準自然数では元の関数と一致する。

`Tables.termLaws` と `Tables.pathLaws` の連言を $`G_h`$ とする。これらは数だけを量化する。前者は部分項の符号が小さいこと、層数の上限、[4 節](01-def.md)の比較規則などを述べる。後者は各 $`i\le h`$ で、語の比較を先頭文字と残りの語に分けられること、図式が `Forward` を満たし次の図式への降下に `Accepted` があることなどを述べる。自然数上の順序を表す算術式を次のように選ぶ。

```math
\widehat R_h(x,y) \iff G_h \land R_h(x,y).
```

標準自然数で $`G_h`$ が成り立つことを `Codes.Fits.sound` で証明した。従ってこの式は標準自然数で再帰的な線形順序を表す。$`G_h`$ が偽のモデルでは比較は空になり、どの非空集合にも極小元がある。以下では $`G_h`$ が真のモデルを扱う。

## モデル内での極小元

任意の Henkin モデルを取る。以下の集合はすべてモデルの集合変数の範囲で取り、必要な集合の存在を内包公理で示す。$`R=R_h`$ と略す。

1. $`A`$ を、極小元のないどの集合にも入らない数の集合とする。すなわち各元に同じ集合内の先行元がある集合をすべて除く。$`A`$ は下に閉じる。実際、$`y\,R\,x`$ で $`y`$ を含む反例集合があれば、そこに $`x`$ を加えても反例である。$`A`$ 上の $`R`$ は定義により整礎である。
2. 直接の部分項がすべて $`A`$ に入る項に制限する。語の比較に極小元のない非空集合があれば、空語以外からデータの数と書き込みを順に最小にし、この先頭文字を持つ語だけを残す。先頭を取り除いた語の集合にも極小元はない。そこで、このような反例を持つ図式全体を内包で集める。[1 節](01-def.md)の極小図式を選ぶと、同じ操作でそこからさらに降下できて矛盾する。層数を先に最小にすれば、引数の比較にも極小元がある。
3. $`A`$ に入らない数があれば、自然数順で最小のものを取ると、その直接の部分項はすべて $`A`$ に入る。そこで、この制限を満たし $`A`$ に入らないものの中で、引数が極小の $`y`$ を選ぶ。非項は引数の比較でも先頭に自然数順で置く。
4. $`x\,R\,y`$ かつ $`x\notin A`$ となる $`x`$ を自然数順で最小に取る。比較式の第 2 条件なら $`A`$ の下方閉性に反する。第 1 条件なら $`x`$ の直接の部分項はすべて $`y`$ より小さく、符号も $`x`$ より小さいので $`A`$ に入る。従って $`x`$ 自身が $`y`$ の選び方に反する。非項の場合も先頭の自然数順から同じ矛盾が出る。

これで各モデルで極小元の存在が従う。二ソート一階論理の完全性により `Tables.proof` が Hilbert 証明を与える。`FR.covered` は各断片をこの表示に埋め込む。[4 節](01-def.md)の結果と合わせると

```math
\begin{aligned}
\psi(J_h) &\lt \operatorname{otp}(\mathrm{OT}_h) \le \lvert Z_2\rvert, \cr
\psi(J_\omega) &= \sup_{h\lt\omega}\operatorname{otp}(\mathrm{OT}_h)
\le \lvert Z_2\rvert.
\end{aligned}
```

## Lean による形式化

| ファイル | Lean で検査した内容 |
| --- | --- |
| [Internal.lean](../Internal.lean) | モデル内で図式から語へ、語から項へ極小元原理を移す `words`、`terms`、`minimum` |
| [Arithmetic.lean](../Arithmetic.lean) | 数の関数と条件を算術式で表し、各モデルでの解釈を証明 |
| [Guard.lean](../Guard.lean) | 条件つき比較の最小元原理 `guarded_minimum`、Hilbert 証明 `Tables.proof`、`Presentation` の構成 |
| [Primitive.lean](../Primitive.lean) | 原始再帰的な表の構成と算術式への変換 |
| [Checker.lean](../Checker.lean) | 11 規則の数による検査、証明書との同値性 `verify_iff`、原始再帰性 `verifyPR` |
| [Codes.lean](../Codes.lean) | 有限項の符号、合法性の両方向 `names_active` と `active_names`、比較の一致 `lt_iff` |
| [Recursive.lean](../Recursive.lean) | 数の符号での合法性と比較の原始再帰性 `activePR`、`ltPR`、`lexPR` |
| [Upper.lean](../Upper.lean) | 各断片の埋め込み `FR.covered`、上界 `FR.upper`、主定理 `FR.equality` |

ここでの再帰性は Lean の `PrimrecRel` や `ComputablePred` による証明である。`Compare.lean` の `before` は直接実行できる。証明書の検査と合法性は命題として定義しており、検査用の実行ファイルは含めていない。

---

[概要](../README-ja.md) | [有限反映と崩壊関数の定義](01-def.md) | [下界](03-lower.md)
