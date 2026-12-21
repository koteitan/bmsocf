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

$`E`$ は単射であり、合法な項の符号はちょうど `Codes.Active h` を満たす数である。項の比較、語の比較、語の全書き込みがある項より小さいかの検査を同時に行う。どの再帰呼出しでも入力の二つの符号の和が減る。そこで和の小さい順に計算した表を参照できる。[付録](01-def.md#降下の証明の符号化)の証明書検査を含め、合法性と比較は原始再帰的である。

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
\psi(J_h) &\lt \mathrm{otp}(\mathrm{OT}_h) \le \lvert Z_2\rvert, \cr
\psi(J_\omega) &= \sup_{h\lt\omega}\mathrm{otp}(\mathrm{OT}_h)
\le \lvert Z_2\rvert.
\end{aligned}
```

## Lean による形式化

[1〜4 節](01-def.md)の定義と、上界の証明に使うファイルをまとめる。

| ファイル | Lean で検査した内容 |
| --- | --- |
| [Collapse.lean](../Collapse.lean) | 有限支持の上限と可算性の条件を持つ一般の整列順序での $`\psi`$ の定義、閉包と最小性、比較式、単射性、抜けがないこと、根の極限、語の極小元 `kb_min`、項の整礎性の帰納法 `terms_wf` |
| [FiniteReflection.lean](../FiniteReflection.lean) | 証明書と降下の対応 `step_iff`、具体的な $`F(\Omega)`$ の整礎性 `head_wf`、崩壊関数 `psiFR`、根の極限 `limit`、[6 節](03-lower.md)の下界 `FR.lower` |
| [Terms.lean](../Terms.lean) | 有限項 $`\mathrm{OT}_h`$ と値の一意性、4 節の順序型の上下界 `root_lt_type` と `type_le_next`、全断片の上限 `sup_types`、各断片の埋め込みから上界を得る `upper_of_covered` |
| [Compare.lean](../Compare.lean) | 有限項の比較関数 `before` と、合法な項では比較結果が順序数の大小に一致すること `before_iff` |
| [Internal.lean](../Internal.lean) | モデル内で図式から語へ、語から項へ極小元原理を移す `words`、`terms`、`minimum` |
| [Arithmetic.lean](../Arithmetic.lean) | 数の関数と条件を算術式で表し、各モデルでの解釈を証明 |
| [Guard.lean](../Guard.lean) | 条件つき比較の最小元原理 `guarded_minimum`、Hilbert 証明 `Tables.proof`、`Presentation` の構成 |
| [Primitive.lean](../Primitive.lean) | 原始再帰的な表の構成と算術式への変換 |
| [Checker.lean](../Checker.lean) | 11 規則の数による検査、証明書との同値性 `verify_iff`、原始再帰性 `verifyPR` |
| [Codes.lean](../Codes.lean) | 有限項の符号、合法性の両方向 `names_active` と `active_names`、比較の一致 `lt_iff` |
| [Recursive.lean](../Recursive.lean) | 数の符号での合法性と比較の原始再帰性 `activePR`、`ltPR`、`lexPR` |
| [Upper.lean](../Upper.lean) | 各断片の埋め込み `FR.covered`、上界 `FR.upper`、主定理 `FR.equality` |

[付録の証明書](01-def.md#降下の証明の符号化)の規則番号と [FiniteReflection.lean](../FiniteReflection.lean#L42-L68) の対応は次の通りである。

| 番号 | 役割 | 行の種類 |
| --- | --- | --- |
| 0–2 | 初期仮定の読み出し | `order`、`bounded`、`ancestor` |
| 3–4 | 推移律、辺から順序を得る規則 | `trans`、`forget` |
| 5 | 有限反映の共通の前提 $`P`$ を確認 | `prepare` |
| 6–10 | コピーの位置と辺を得る | `prefixOrder`、`imageBound`、`prefixRow`、`inside`、`boundary` |

コピーの内部の順序と辺の保存は、どちらも `inside` で扱う。規則と降下の定義は [CertificateSyntax.lean](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateSyntax.lean) の `Rule` と `Accepted` に従う。

[1 節の整礎性](01-def.md#整礎性の根拠)の共通の上界は [CertificateRank.initial](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateRank.lean#L26)、上界の降下は [CertificateTraceSound.transfer](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateTraceSound.lean#L50) を使う。[Reflection.internalMinimum](../Reflection.lean) がモデル内の極小元の存在を示す。

ここでの再帰性は Lean の `PrimrecRel` や `ComputablePred` による証明である。`Compare.lean` の `before` は直接実行できる。証明書の検査と合法性は命題として定義しており、検査用の実行ファイルは含めていない。

## 既存の構成との関係

- [bms-wo-sigma-1 の Por.reflect](https://github.com/koteitan/bms-wo-sigma-1/blob/a5fd68e4825e7134bd5624f930d8243574a73b79/Por/Reflection.lean) は、内部の辺と低い層の上端述語を一つの有限図式として反映する。1 節ではそのうち正の情報を使った。重複のある $`Y`$ は、異なる点を昇順に並べて反映し、元の添字に戻せばよい。固定 $`h`$ での証明可能性には `z2_eq_bm4` の有限層の解釈を使った。二つの関係の外延が等しいという仮定はない。
- 崩壊の条件は [Freund, Π¹₁-Comprehension as a Well-Ordering Principle, 定義 1.2 と命題 2.6](https://arxiv.org/pdf/1809.06759) の Bachmann–Howard 型である。ここでの選択は、入力を有限反映の証明つき降下列にし、各文字に支持を置いた点にある。
- [新井氏の論文の定理 1.4](https://arxiv.org/pdf/2311.12459#page=2) と [oa-of-pi-n-collection-lean の対応表](https://github.com/koteitan/oa-of-pi-n-collection-lean/blob/04b889b95cc7d6f319b3175add67936b1acb0b2e/notes/00-paper-map.md) から、有限段階を外で固定し、その上限を取る形を参考にした。論文の同箇所では $`Z_2`$ に従属選択を含めている。本稿の理論は [Item1SchemaChallenge.Z2](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/SchemaChallenge.lean) に固定した。$`J_h`$ と新井氏の $`I_N`$ の対応、二つの $`\psi`$ の各段での一致は主張しない。

---

[概要](../README-ja.md) | [有限反映と崩壊関数の定義](01-def.md) | [下界](03-lower.md)
