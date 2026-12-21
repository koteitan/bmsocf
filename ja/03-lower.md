[← Back](../README.md) | [Chinese (Simplified)](../zh-hans/03-lower.md) | [Chinese (Traditional)](../zh-hant/03-lower.md) | [English](../en/03-lower.md) | [Japanese](../ja/03-lower.md) | [Korean](../ko/03-lower.md)

# 6. BMS による下界 — $`\lvert Z_2\rvert \le \psi_{\mathrm{FR}}(J_\omega)`$

[概要](../README-ja.md) | [有限反映と崩壊関数の定義](01-def.md) | [上界](02-upper.md)

ここで初めて BM4 の展開を使う。巨大数を定める活性化関数は使わず、任意の自然数での真の展開を扱う。順序型の比較はゼロ行を除いた [GeneratedArray](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation/BMS/WellFoundedness.lean) と `GeneratedStrictDescent` 上で行う。

$`h`$ 行以下の行列 $`M`$ の各列を、左から順に図式 $`D_h(M)`$ の点とする。[1 節](01-def.md#図式と初期仮定)の初期辺の集合 $`A_k(D_h(M))`$ には、第 $`j`$ 列から第 $`k`$ 行の親を 1 回以上たどって第 $`i`$ 列に着くような対 $`(i,j)`$ をすべて入れる。親の定義は Koteitan「バシク行列の数式的定義」に従う。行と列は 0 から数え、存在しない行の初期辺の集合は空とする。

行数は展開で増えない。[expansionAccepted](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/StandardCertificate.lean) によって、真の展開 1 回ごとに

```math
D_h(M[n]) \lt_h D_h(M)
```

の証明がある。ここで使う反映が [1 節](01-def.md)の同時コピーである。悪い部分の各列を別々に反映すると列間の辺の保存が保証されない。

$`\rho_h(D) = \sup \{\rho_h(E)+1 \mid E \lt_h D\}`$ と置く。生成行列 $`M`$ の BM4 での位置を $`\mathrm{pos}(M)`$ とすると

```math
\mathrm{pos}(M) \le \rho_h(D_h(M)).
```

実際、$`M`$ より小さい行列は有限回の真の展開で得られる。従ってその図式のランクは真に小さい。$`M`$ に関する整礎帰納法で従う。

一方、$`D`$ で終わり、全欄が空の任意の合法な語 $`t`$ に対し $`\rho_h(D) \le \psi(t)`$ である。任意の $`E \lt_h D`$ に対し証明を一つ付けて語を延長できる。延長語は $`t`$ より小さく支持が空なので、崩壊値も真に小さくなる。これで $`D`$ に関する整礎帰納法が使える。特に $`D`$ だけの語は根より小さい。$`h`$ 層図式の集合を $`\mathcal D_h`$ と書くと、次の評価が得られる。

```math
\begin{aligned}
\lvert Z_2\rvert &= \mathrm{otp}(\mathrm{BM4}) \cr
&\le \sup_{h \lt \omega}\ \sup_{D \in \mathcal D_h} \bigl(\rho_h(D)+1\bigr) \cr
&\le \sup_{h \lt \omega} \psi(J_h) \cr
&= \psi(J_\omega).
\end{aligned}
```

[5 節](02-upper.md)と合わせると冒頭の等式が得られる。途中に現れた図式ランクの上限も同じ値になる。特定の行列の位置と特定の語の崩壊値とが一致するとは限らない。

## 主定理と帰結

`FR.equality`、`FR.roots_eq`、`FR.height_eq`、`FR.sup_types` により、6 節の図式ランクの上限 $`\delta`$ も含めて次が成り立つ。

```math
\begin{aligned}
\lvert Z_2\rvert &= \delta = \psi_{\mathrm{FR}}(J_\omega) \cr
&= \sup_{h \lt \omega} \psi_{\mathrm{FR}}(J_h) \cr
&= \sup_{h \lt \omega} \mathrm{otp}(\mathrm{OT}_h).
\end{aligned}
```

さらに `FR.fragment_lt` により、個々の断片の順序型はすべて $`\lvert Z_2\rvert`$ 未満である。`#print axioms FR.equality` の出力は `propext`、`Classical.choice`、`Quot.sound` のみである。

## Lean による形式化

| ファイル | Lean で検査した内容 |
| --- | --- |
| [Reflection.lean](../Reflection.lean) | 標準モデルの全図式での整礎性 `step_wf`、任意のモデル内の極小元 `internalMinimum`、BM4 の位置の評価 `position_le`、$`\mathrm{z2Ordinal} \le \mathrm{height}`$ を示す `lower`、語の値でランクを抑える十分条件 `pathBound` |

---

[概要](../README-ja.md) | [有限反映と崩壊関数の定義](01-def.md) | [上界](02-upper.md)
