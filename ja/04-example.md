[← Back](../README-ja.md)

# 7. BMS と BMSOCF の対応例

$`\Omega=\omega_1`$ を最小の非可算順序数とする。BMSOCF 欄には、[3 節](01-def.md#3-崩壊関数)の順序数を引数に取る崩壊関数 $`\widehat\psi=\widehat\psi_{\mathrm{FR}}`$ を使う。引数は崩壊前の順序でその位置より前にある部分の順序型である。BMS の `()` は空行列を表す。

下付きの $`\psi_0`$ は [`ebp2bms` の拡張 Buchholz の崩壊関数](https://github.com/koteitan/trio/blob/main/ebp2bms/proof/ja/psi.md)である。$`\Omega_\alpha=\psi_\alpha(0)`$、$`\Omega=\Omega_1`$ と書く。例えば $`\varepsilon_0`$ では、二つの関数に渡す引数が異なる。

```math
\varepsilon_0=\psi_0(\Omega)=\widehat\psi(\Omega^2).
```

[0 から Γ 数まで](#0-から-γ-数まで) | [Γ 数から SRO まで](#γ-数から-sro-まで) | [SRO を超える例](#sro-を超える例) | [BMSOCF 欄の読み方](#bmsocf-欄の読み方) | [計算と証明](04-calculation.md)

右端の欄では、自然数と [8 節の添字付き崩壊関数](05-indexed.md)を使う。$`\widehat\psi_0=\widehat\psi`$、$`\widehat\psi_1(0)=\Omega`$ である。SVO までは自然数、$`\widehat\psi_v`$、乗法だけを使う。LVO 以降では、ハットのない $`\psi_0`$ を明示した行に「併用」と記した。既出の値を使う行では、その値の定義も引き継ぐ。

## 0 から Γ 数まで

`(0)(1)(2)(3)` 以降で数字が 1 ずつ増える行では、右端の式も外から $`0,1,2,3,\ldots`$ と添字を一つずつ増やす。[8 節の計算](05-indexed.md#添字を順に上げるとき)により、最後の添字が $`n\ge 2`$ なら、値は $`\omega`$ を $`n+1`$ 個積んだべき塔になる。

| 順序数 | 拡張 Buchholz | BMS | BMSOCF | 添字付き $`\widehat\psi_v`$ による式 |
| --- | --- | --- | --- | --- |
| $`0`$ | $`0`$ | `()` | $`\widehat\psi(0)`$ | $`0`$ |
| $`1`$ | $`\psi_0(0)`$ | `(0)` | $`\widehat\psi(1)`$ | $`1`$ |
| $`2`$ | $`\psi_0(0)\cdot 2`$ | `(0)(0)` | $`\widehat\psi(2)`$ | $`2`$ |
| $`3`$ | $`\psi_0(0)\cdot 3`$ | `(0)(0)(0)` | $`\widehat\psi(3)`$ | $`3`$ |
| $`\omega`$ | $`\psi_0(1)`$ | `(0)(1)` | $`\widehat\psi(\Omega)`$ | $`\widehat\psi_0(\widehat\psi_1(0))`$ |
| $`\omega+1`$ | $`\psi_0(1)+1`$ | `(0)(1)(0)` | $`\widehat\psi(\omega)`$ | $`\widehat\psi_0(\widehat\psi_0(\widehat\psi_1(0)))`$ |
| $`\omega+2`$ | $`\psi_0(1)+2`$ | `(0)(1)(0)(0)` | $`\widehat\psi(\omega+1)`$ | $`\widehat\psi_0(\widehat\psi_0(\widehat\psi_0(\widehat\psi_1(0))))`$ |
| $`\omega\cdot 2`$ | $`\psi_0(1)\cdot 2`$ | `(0)(1)(0)(1)` | $`\widehat\psi(\Omega+1)`$ | $`\widehat\psi_0(\widehat\psi_1(1))`$ |
| $`\omega\cdot 3`$ | $`\psi_0(1)\cdot 3`$ | `(0)(1)(0)(1)(0)(1)` | $`\widehat\psi(\Omega+2)`$ | $`\widehat\psi_0(\widehat\psi_1(2))`$ |
| $`\omega^2`$ | $`\psi_0(2)`$ | `(0)(1)(1)` | $`\widehat\psi(\Omega+\omega)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_0(\widehat\psi_1(0))))`$ |
| $`\omega^2+\omega`$ | $`\psi_0(2)+\omega`$ | `(0)(1)(1)(0)(1)` | $`\widehat\psi(\Omega+\omega+1)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_0(\widehat\psi_0(\widehat\psi_1(0)))))`$ |
| $`\omega^3`$ | $`\psi_0(3)`$ | `(0)(1)(1)(1)` | $`\widehat\psi(\Omega+\omega^2)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_0(\widehat\psi_1(\widehat\psi_0(\widehat\psi_1(0))))))`$ |
| $`\omega^\omega`$ | $`\psi_0(\omega)`$ | `(0)(1)(2)` | $`\widehat\psi(\Omega\cdot 2)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_1(0)))`$ |
| $`\omega^\omega\cdot 2`$ | $`\psi_0(\omega)\cdot 2`$ | `(0)(1)(2)(0)(1)(2)` | $`\widehat\psi(\Omega\cdot 2+1)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_1(1)))`$ |
| $`\omega^{\omega+1}`$ | $`\psi_0(\omega+1)`$ | `(0)(1)(2)(1)` | $`\widehat\psi(\Omega\cdot 2+\omega)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_1(\widehat\psi_0(\widehat\psi_1(0)))))`$ |
| $`\omega^{\omega\cdot 2}`$ | $`\psi_0(\omega\cdot 2)`$ | `(0)(1)(2)(1)(2)` | $`\widehat\psi(\Omega\cdot 2+\omega^\omega)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_1(\widehat\psi_0(\widehat\psi_1(\widehat\psi_1(0))))))`$ |
| $`\omega^{\omega^2}`$ | $`\psi_0(\omega^2)`$ | `(0)(1)(2)(2)` | $`\widehat\psi(\Omega\cdot 3)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_1(\widehat\psi_1(0))))`$ |
| $`\omega^{\omega^3}`$ | $`\psi_0(\omega^3)`$ | `(0)(1)(2)(2)(2)` | $`\widehat\psi(\Omega\cdot 4)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_1(\widehat\psi_1(\widehat\psi_1(0)))))`$ |
| $`\omega^{\omega^\omega}`$ | $`\psi_0(\omega^\omega)`$ | `(0)(1)(2)(3)` | $`\widehat\psi(\Omega\cdot\omega)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(0)))`$ |
| $`\omega^{\omega^{\omega^\omega}}`$ | $`\psi_0(\omega^{\omega^\omega})`$ | `(0)(1)(2)(3)(4)` | $`\widehat\psi(\Omega\cdot \omega^\omega)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(\widehat\psi_3(0))))`$ |
| $`\omega^{\omega^{\omega^{\omega^\omega}}}`$ | $`\psi_0(\omega^{\omega^{\omega^\omega}})`$ | `(0)(1)(2)(3)(4)(5)` | $`\widehat\psi(\Omega\cdot \omega^{\omega^\omega})`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(\widehat\psi_3(\widehat\psi_4(0)))))`$ |
| $`\omega^{\omega^{\omega^{\omega^{\omega^\omega}}}}`$ | $`\psi_0(\omega^{\omega^{\omega^{\omega^\omega}}})`$ | `(0)(1)(2)(3)(4)(5)(6)` | $`\widehat\psi(\Omega\cdot \omega^{\omega^{\omega^\omega}})`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(\widehat\psi_3(\widehat\psi_4(\widehat\psi_5(0))))))`$ |
| $`\varepsilon_0`$ | $`\psi_0(\Omega)`$ | `(0,0)(1,1)` | $`\widehat\psi(\Omega^2)`$ | $`\widehat\psi_0(\widehat\psi_1(0)\cdot \widehat\psi_1(0))`$ |
| $`\varepsilon_0+1`$ | $`\psi_0(\Omega)+1`$ | `(0,0)(1,1)(0,0)` | $`\widehat\psi(\varepsilon_0)`$ | $`\widehat\psi_0(\widehat\psi_0(\widehat\psi_1(0)\cdot \widehat\psi_1(0)))`$ |
| $`\varepsilon_1`$ | $`\psi_0(\Omega\cdot 2)`$ | `(0,0)(1,1)(1,1)` | $`\widehat\psi(\Omega^2+1)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_1(0)\cdot \widehat\psi_1(0)))`$ |
| $`\varepsilon_\omega`$ | $`\psi_0(\Omega\cdot \omega)`$ | `(0,0)(1,1)(2,0)` | $`\widehat\psi(\Omega^2+\omega)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(\widehat\psi_1(0)\cdot \widehat\psi_1(0))))`$ |
| $`\zeta_0=\varphi_2(0)`$ | $`\psi_0(\Omega^2)`$ | `(0,0)(1,1)(2,1)` | $`\widehat\psi(\Omega^2+\Omega)`$ | $`\widehat\psi_0(\widehat\psi_1(0)\cdot \widehat\psi_1(1))`$ |
| $`\zeta_1`$ | $`\psi_0(\Omega^2\cdot 2)`$ | `(0,0)(1,1)(2,1)(1,1)(2,1)` | $`\widehat\psi(\Omega^2+\Omega+1)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_1(0)\cdot \widehat\psi_1(1)))`$ |
| $`\zeta_\omega`$ | $`\psi_0(\Omega^2\cdot \omega)`$ | `(0,0)(1,1)(2,1)(2,0)` | $`\widehat\psi(\Omega^2+\Omega+\omega)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(\widehat\psi_1(0)\cdot \widehat\psi_1(1))))`$ |
| $`\eta_0=\varphi_3(0)`$ | $`\psi_0(\Omega^3)`$ | `(0,0)(1,1)(2,1)(2,1)` | $`\widehat\psi(\Omega^2+\Omega\cdot 2)`$ | $`\widehat\psi_0(\widehat\psi_1(0)\cdot \widehat\psi_1(2))`$ |
| $`\varphi_\omega(0)`$ | $`\psi_0(\Omega^\omega)`$ | `(0,0)(1,1)(2,1)(3,0)` | $`\widehat\psi(\Omega^2+\Omega\cdot\omega)`$ | $`\widehat\psi_0(\widehat\psi_1(0)\cdot \widehat\psi_1(\widehat\psi_0(\widehat\psi_1(0))))`$ |
| $`\Gamma_0`$ | $`\psi_0(\Omega^\Omega)`$ | `(0,0)(1,1)(2,1)(3,1)` | $`\widehat\psi(\Omega^2\cdot 2)`$ | $`\widehat\psi_0(\widehat\psi_1(0)\cdot \widehat\psi_1(\widehat\psi_1(0)))`$ |
| $`\Gamma_1`$ | $`\psi_0(\Omega^\Omega\cdot 2)`$ | `(0,0)(1,1)(2,1)(3,1)(1,1)(2,1)(3,1)` | $`\widehat\psi(\Omega^2\cdot 2+1)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_1(0)\cdot \widehat\psi_1(\widehat\psi_1(0))))`$ |
| $`\Gamma_\omega`$ | $`\psi_0(\Omega^\Omega\cdot \omega)`$ | `(0,0)(1,1)(2,1)(3,1)(2,0)` | $`\widehat\psi(\Omega^2\cdot 2+\omega)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(\widehat\psi_1(0)\cdot \widehat\psi_1(\widehat\psi_1(0)))))`$ |

## Γ 数から SRO まで

ここからは [`ebp2bms` の対応表](https://github.com/koteitan/trio/blob/main/ebp2bms/sheet/0/README.md)に合わせ、順序数を拡張 Buchholz の式で書く。トリオ数列は BMS の各列を 3 成分で書いたものである。例えば `(0,0)(1,1)` と `(0,0,0)(1,1,0)` は同じ順序数を表す。

順序数欄の「—」は、拡張 Buchholz の式とは別の名前を付けていないことを表す。$`b=\psi_0(\Omega_\omega)`$ はペア数列の上限である。

### ペア数列の上限まで

右端の「併用」は、[8 節の計算](05-indexed.md#非可算の倍数を入れる場合)で引数を作り、拡張 Buchholz の $`\psi_0`$ で可算順序数に崩した等式である。例えば LVO の引数 $`\Omega^{\Omega^\Omega}`$ も BHO の引数 $`\Omega_2`$ も $`\widehat\psi_0`$ の定義域を超える。これらの値を $`\widehat\psi_v`$ だけで与える有限の式はここでは得ていない。

以下では BMSOCF 欄に等式と下界を区別して書く。$`x`$ をその行の順序数とし、$`F(a)=\widehat\psi(\Omega^{a+\omega})`$ と置く。例えば BHO の行は

```math
\mathrm{LVO}\lt \widehat\psi(\Omega^{\mathrm{LVO}+\omega})\lt\mathrm{BHO}
```

を意味する。下界の引数には、それより小さい既出の順序数を使う。これらの行で等式が得にくい理由は[単射性と引数の制約](04-calculation.md#単射性と引数の制約)で説明する。

| 順序数 | 拡張 Buchholz | トリオ数列 | BMSOCF | 添字付き $`\widehat\psi_v`$ による式 |
| --- | --- | --- | --- | --- |
| $`\Gamma_0`$ | $`\psi_0(\Omega^\Omega)`$ | `(0,0,0)(1,1,0)(2,1,0)(3,1,0)` | $`\widehat\psi(\Omega^2\cdot 2)`$ | $`\widehat\psi_0(\widehat\psi_1(0)\cdot \widehat\psi_1(\widehat\psi_1(0)))`$ |
| $`\varphi(1,1,0)`$ | $`\psi_0(\Omega^{\Omega+1})`$ | `(0,0,0)(1,1,0)(2,1,0)(3,1,0)(2,1,0)` | $`\widehat\psi(\Omega^2\cdot 2+\Omega)`$ | $`\widehat\psi_0(\widehat\psi_1(0)\cdot \widehat\psi_1(\widehat\psi_1(1)))`$ |
| $`\varphi(2,0,0)`$ | $`\psi_0(\Omega^{\Omega\cdot 2})`$ | `(0,0,0)(1,1,0)(2,1,0)(3,1,0)(2,1,0)(3,1,0)` | $`\widehat\psi(\Omega^2\cdot 3)`$ | $`\widehat\psi_0(\widehat\psi_1(0)\cdot \widehat\psi_1(\widehat\psi_1(\widehat\psi_1(0))))`$ |
| $`\varphi(1,0,0,0)`$ | $`\psi_0(\Omega^{\Omega^2})`$ | `(0,0,0)(1,1,0)(2,1,0)(3,1,0)(3,1,0)` | $`\widehat\psi(\Omega^3)`$ | $`\widehat\psi_0(\widehat\psi_1(0)\cdot \widehat\psi_1(0)\cdot \widehat\psi_1(0))`$ |
| $`\mathrm{SVO}`$ | $`\psi_0(\Omega^{\Omega^\omega})`$ | `(0,0,0)(1,1,0)(2,1,0)(3,1,0)(4,0,0)` | $`\widehat\psi(\Omega^\omega)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(0)\cdot \widehat\psi_1(1)))`$ |
| $`\mathrm{LVO}`$ | $`\psi_0(\Omega^{\Omega^\Omega})`$ | `(0,0,0)(1,1,0)(2,1,0)(3,1,0)(4,1,0)` | $`\widehat\psi(\Omega^{\mathrm{SVO}+\omega})\lt \mathrm{LVO}`$ | 併用　$`\psi_0(\widehat\psi_1(\widehat\psi_2(0)\cdot \widehat\psi_1(0)\cdot \widehat\psi_1(0)))`$ |
| $`\mathrm{BHO}`$ | $`\psi_0(\Omega_2)`$ | `(0,0,0)(1,1,0)(2,2,0)` | $`\widehat\psi(\Omega^{\mathrm{LVO}+\omega})\lt \mathrm{BHO}`$ | 併用　$`\psi_0(\widehat\psi_2(0))`$ |
| — | $`\psi_0(\Omega_3)`$ | `(0,0,0)(1,1,0)(2,2,0)(3,3,0)` | $`\widehat\psi(\Omega^{\mathrm{BHO}+\omega})\lt x`$ | 併用　$`\psi_0(\widehat\psi_3(0))`$ |
| — | $`\psi_0(\Omega_4)`$ | `(0,0,0)(1,1,0)(2,2,0)(3,3,0)(4,4,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_3)+\omega})\lt x`$ | 併用　$`\psi_0(\widehat\psi_4(0))`$ |
| $`b`$ | $`\psi_0(\Omega_\omega)`$ | `(0,0,0)(1,1,1)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_4)+\omega})\lt b`$ | 併用　$`\psi_0(\widehat\psi_{\widehat\psi_0(\widehat\psi_1(0))}(0))`$ |

$`\psi_0(\Omega_\omega)`$ がペア数列の上限で、ここで初めて第 3 成分に 1 が現れる。SVO と LVO はそれぞれ小・大 Veblen 順序数、BHO は Bachmann–Howard 順序数である。

### 第 3 成分を使う例

$`\Omega_\omega^2`$ は $`\Omega_\omega`$ の二乗であり、$`\Omega_{\omega^2}`$ は添字が $`\omega^2`$ の順序数である。トリオ数列でもこの二つの形は異なる。

$`c`$ の行の上界には、幅 3 で 3 層とも初期辺が $`\{(0,1),(0,2)\}`$ の図式を使う。$`B`$ はこの図式に対する[空欄の位置の順序型](#sro-を超える例)である。3 列目の親が全ての行で先頭列なので、[6 節](03-lower.md)からこの上界が得られる。

右端で $`b,c,d,e,f`$ を使う場合は、既出の行の「併用」の式を代入する。添字に繰り返し現れる $`\omega`$ は $`\widehat\psi_0(\widehat\psi_1(0))`$ の略である。[右端の式の計算](#既出の値を引数に使う行)では、$`\widehat\psi_2`$ で区間を指定する。

同じ接頭辞を持つ行をまとめた。例えば $`c`$ の行列に `(1,1,0)` を付けると $`c`$ の次の $`\varepsilon`$ 数になり、さらに `(2,1,0)` を付けると $`c`$ の次の $`\zeta`$ 数になる。[計算の根拠](04-calculation.md#大きな引数の計算)は $`b,c,d,e,f`$ に共通である。

| 順序数 | 拡張 Buchholz | トリオ数列 | BMSOCF | 添字付き $`\widehat\psi_v`$ による式 |
| --- | --- | --- | --- | --- |
| $`b\cdot\omega`$ | $`\psi_0(\Omega_\omega+1)`$ | `(0,0,0)(1,1,1)(1,0,0)` | $`\widehat\psi(\Omega\cdot b+\omega)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(\widehat\psi_1(0)\cdot b)))`$ |
| $`b\cdot\omega^\omega`$ | $`\psi_0(\Omega_\omega+\omega)`$ | `(0,0,0)(1,1,1)(1,0,0)(2,0,0)` | $`\widehat\psi(\Omega\cdot b+\omega^\omega)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(\widehat\psi_2(\widehat\psi_1(0)\cdot b))))`$ |
| $`\varepsilon_{b+1}`$ | $`\psi_0(\Omega_\omega+\Omega)`$ | `(0,0,0)(1,1,1)(1,1,0)` | $`\widehat\psi(\Omega^2+b)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(0)\cdot b+\widehat\psi_1(0)\cdot \widehat\psi_1(0)))`$ |
| $`\zeta_{b+1}`$ | $`\psi_0(\Omega_\omega+\Omega^2)`$ | `(0,0,0)(1,1,1)(1,1,0)(2,1,0)` | $`\widehat\psi(\Omega^2+\Omega+b)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(0)\cdot b+\widehat\psi_1(0)\cdot \widehat\psi_1(1)))`$ |
| $`\Gamma_{b+1}`$ | $`\psi_0(\Omega_\omega+\Omega^\Omega)`$ | `(0,0,0)(1,1,1)(1,1,0)(2,1,0)(3,1,0)` | $`\widehat\psi(\Omega^2\cdot 2+b)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(0)\cdot b+\widehat\psi_1(0)\cdot \widehat\psi_1(\widehat\psi_1(0))))`$ |
| $`c`$ | $`\psi_0(\Omega_\omega\cdot 2)`$ | `(0,0,0)(1,1,1)(1,1,1)` | $`\Gamma_{b+1}\lt\widehat\psi(\Omega^{b+\omega})\lt c\le\widehat\psi(B)`$ | 併用　$`\psi_0(\widehat\psi_{\omega}(\widehat\psi_{\omega}(0)))`$ |
| $`c\cdot\omega`$ | $`\psi_0(\Omega_\omega\cdot 2+1)`$ | `(0,0,0)(1,1,1)(1,1,1)(1,0,0)` | $`\widehat\psi(\Omega\cdot c+\omega)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(\widehat\psi_1(0)\cdot c)))`$ |
| $`\varepsilon_{c+1}`$ | $`\psi_0(\Omega_\omega\cdot 2+\Omega)`$ | `(0,0,0)(1,1,1)(1,1,1)(1,1,0)` | $`\widehat\psi(\Omega^2+c)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(0)\cdot c+\widehat\psi_1(0)\cdot \widehat\psi_1(0)))`$ |
| $`\zeta_{c+1}`$ | $`\psi_0(\Omega_\omega\cdot 2+\Omega^2)`$ | `(0,0,0)(1,1,1)(1,1,1)(1,1,0)(2,1,0)` | $`\widehat\psi(\Omega^2+\Omega+c)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(0)\cdot c+\widehat\psi_1(0)\cdot \widehat\psi_1(1)))`$ |
| $`\Gamma_{c+1}`$ | $`\psi_0(\Omega_\omega\cdot 2+\Omega^\Omega)`$ | `(0,0,0)(1,1,1)(1,1,1)(1,1,0)(2,1,0)(3,1,0)` | $`\widehat\psi(\Omega^2\cdot 2+c)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(0)\cdot c+\widehat\psi_1(0)\cdot \widehat\psi_1(\widehat\psi_1(0))))`$ |
| $`d`$ | $`\psi_0(\Omega_\omega^2)`$ | `(0,0,0)(1,1,1)(2,1,0)(1,1,1)` | $`\widehat\psi(\Omega^{c+\omega})\lt d`$ | 併用　$`\psi_0(\widehat\psi_{\omega}(\widehat\psi_{\widehat\psi_0(\omega)}(0)\cdot \widehat\psi_{\omega}(0)))`$ |
| $`d\cdot\omega`$ | $`\psi_0(\Omega_\omega^2+1)`$ | `(0,0,0)(1,1,1)(2,1,0)(1,1,1)(1,0,0)` | $`\widehat\psi(\Omega\cdot d+\omega)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(\widehat\psi_1(0)\cdot d)))`$ |
| $`\varepsilon_{d+1}`$ | $`\psi_0(\Omega_\omega^2+\Omega)`$ | `(0,0,0)(1,1,1)(2,1,0)(1,1,1)(1,1,0)` | $`\widehat\psi(\Omega^2+d)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(0)\cdot d+\widehat\psi_1(0)\cdot \widehat\psi_1(0)))`$ |
| $`\zeta_{d+1}`$ | $`\psi_0(\Omega_\omega^2+\Omega^2)`$ | `(0,0,0)(1,1,1)(2,1,0)(1,1,1)(1,1,0)(2,1,0)` | $`\widehat\psi(\Omega^2+\Omega+d)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(0)\cdot d+\widehat\psi_1(0)\cdot \widehat\psi_1(1)))`$ |
| $`\Gamma_{d+1}`$ | $`\psi_0(\Omega_\omega^2+\Omega^\Omega)`$ | `(0,0,0)(1,1,1)(2,1,0)(1,1,1)(1,1,0)(2,1,0)(3,1,0)` | $`\widehat\psi(\Omega^2\cdot 2+d)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(0)\cdot d+\widehat\psi_1(0)\cdot \widehat\psi_1(\widehat\psi_1(0))))`$ |
| — | $`\psi_0(\Omega_\omega^{\Omega_\omega})`$ | `(0,0,0)(1,1,1)(2,1,0)(3,1,0)(1,1,1)` | $`\widehat\psi(\Omega^{d+\omega})\lt x`$ | 併用　$`\psi_0(\widehat\psi_{\omega}(\widehat\psi_{\widehat\psi_0(\omega)}(0)\cdot \widehat\psi_{\omega}(\widehat\psi_{\omega}(0))))`$ |
| — | $`\psi_0(\Omega_{\omega+1})`$ | `(0,0,0)(1,1,1)(2,1,0)(3,2,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_\omega^{\Omega_\omega})+\omega})\lt x`$ | 併用　$`\psi_0(\widehat\psi_{\widehat\psi_0(\widehat\psi_0(\widehat\psi_1(0)))}(0))`$ |
| — | $`\psi_0(\Omega_{\omega+2})`$ | `(0,0,0)(1,1,1)(2,1,0)(3,2,0)(4,3,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\omega+1})+\omega})\lt x`$ | 併用　$`\psi_0(\widehat\psi_{\widehat\psi_0(\widehat\psi_0(\widehat\psi_0(\widehat\psi_1(0))))}(0))`$ |
| — | $`\psi_0(\Omega_{\omega\cdot 2})`$ | `(0,0,0)(1,1,1)(2,1,0)(3,2,1)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\omega+2})+\omega})\lt x`$ | 併用　$`\psi_0(\widehat\psi_{\widehat\psi_0(\widehat\psi_1(1))}(0))`$ |
| $`e`$ | $`\psi_0(\Omega_{\omega^2})`$ | `(0,0,0)(1,1,1)(2,1,1)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\omega\cdot 2})+\omega})\lt e`$ | 併用　$`\psi_0(\widehat\psi_{\widehat\psi_0(\widehat\psi_1(\widehat\psi_0(\widehat\psi_1(0))))}(0))`$ |
| $`e\cdot\omega`$ | $`\psi_0(\Omega_{\omega^2}+1)`$ | `(0,0,0)(1,1,1)(2,1,1)(1,0,0)` | $`\widehat\psi(\Omega\cdot e+\omega)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(\widehat\psi_1(0)\cdot e)))`$ |
| $`\varepsilon_{e+1}`$ | $`\psi_0(\Omega_{\omega^2}+\Omega)`$ | `(0,0,0)(1,1,1)(2,1,1)(1,1,0)` | $`\widehat\psi(\Omega^2+e)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(0)\cdot e+\widehat\psi_1(0)\cdot \widehat\psi_1(0)))`$ |
| $`\zeta_{e+1}`$ | $`\psi_0(\Omega_{\omega^2}+\Omega^2)`$ | `(0,0,0)(1,1,1)(2,1,1)(1,1,0)(2,1,0)` | $`\widehat\psi(\Omega^2+\Omega+e)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(0)\cdot e+\widehat\psi_1(0)\cdot \widehat\psi_1(1)))`$ |
| $`\Gamma_{e+1}`$ | $`\psi_0(\Omega_{\omega^2}+\Omega^\Omega)`$ | `(0,0,0)(1,1,1)(2,1,1)(1,1,0)(2,1,0)(3,1,0)` | $`\widehat\psi(\Omega^2\cdot 2+e)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(0)\cdot e+\widehat\psi_1(0)\cdot \widehat\psi_1(\widehat\psi_1(0))))`$ |
| — | $`\psi_0(\Omega_{\omega^3})`$ | `(0,0,0)(1,1,1)(2,1,1)(2,1,1)` | $`\widehat\psi(\Omega^{e+\omega})\lt x`$ | 併用　$`\psi_0(\widehat\psi_{\widehat\psi_0(\widehat\psi_1(\widehat\psi_0(\widehat\psi_1(\widehat\psi_0(\widehat\psi_1(0))))))}(0))`$ |
| — | $`\psi_0(\Omega_{\omega^\omega})`$ | `(0,0,0)(1,1,1)(2,1,1)(3,0,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\omega^3})+\omega})\lt x`$ | 併用　$`\psi_0(\widehat\psi_{\widehat\psi_0(\widehat\psi_1(\widehat\psi_1(0)))}(0))`$ |
| — | $`\psi_0(\Omega_{\omega^{\omega^\omega}})`$ | `(0,0,0)(1,1,1)(2,1,1)(3,0,0)(4,0,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\omega^\omega})+\omega})\lt x`$ | 併用　$`\psi_0(\widehat\psi_{\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(0)))}(0))`$ |
| — | $`\psi_0(\Omega_{\varepsilon_0})`$ | `(0,0,0)(1,1,1)(2,1,1)(3,0,0)(4,1,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\omega^{\omega^\omega}})+\omega})\lt x`$ | 併用　$`\psi_0(\widehat\psi_{\widehat\psi_0(\widehat\psi_1(0)\cdot \widehat\psi_1(0))}(0))`$ |
| — | $`\psi_0(\Omega_{\zeta_0})`$ | `(0,0,0)(1,1,1)(2,1,1)(3,0,0)(4,1,0)(5,1,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\varepsilon_0})+\omega})\lt x`$ | 併用　$`\psi_0(\widehat\psi_{\widehat\psi_0(\widehat\psi_1(0)\cdot \widehat\psi_1(1))}(0))`$ |
| — | $`\psi_0(\Omega_{\Gamma_0})`$ | `(0,0,0)(1,1,1)(2,1,1)(3,0,0)(4,1,0)(5,1,0)(6,1,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\zeta_0})+\omega})\lt x`$ | 併用　$`\psi_0(\widehat\psi_{\widehat\psi_0(\widehat\psi_1(0)\cdot \widehat\psi_1(\widehat\psi_1(0)))}(0))`$ |
| — | $`\psi_0(\Omega_{\psi_0(\Omega_2)})`$ | `(0,0,0)(1,1,1)(2,1,1)(3,0,0)(4,1,0)(5,2,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\Gamma_0})+\omega})\lt x`$ | 併用　$`\psi_0(\widehat\psi_{\psi_0(\widehat\psi_2(0))}(0))`$ |
| — | $`\psi_0(\Omega_{\psi_0(\Omega_\omega)})`$ | `(0,0,0)(1,1,1)(2,1,1)(3,0,0)(4,1,1)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\psi_0(\Omega_2)})+\omega})\lt x`$ | 併用　$`\psi_0(\widehat\psi_{\psi_0(\widehat\psi_{\widehat\psi_0(\widehat\psi_1(0))}(0))}(0))`$ |

### SRO に近づく列

ここでは [`ebp2bms` の対応表](https://github.com/koteitan/trio/blob/main/ebp2bms/sheet/2/README.md)に合わせて、拡張 Buchholz の標準項で表せる可算順序数の上限を SRO と呼ぶ。端点の $`\psi(\Omega_{\Omega_{\Omega_{\ddots}}})`$ では $`\psi_0`$ の添字 0 を省略し、$`\Omega`$ の添字が無限に続くことを $`\ddots`$ で表す。

| 順序数 | 拡張 Buchholz | トリオ数列 | BMSOCF | 添字付き $`\widehat\psi_v`$ による式 |
| --- | --- | --- | --- | --- |
| $`f`$ | $`\psi_0(\Omega_\Omega)`$ | `(0,0,0)(1,1,1)(2,1,1)(3,1,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\psi_0(\Omega_\omega)})+\omega})\lt f`$ | 併用　$`\psi_0(\widehat\psi_{\widehat\psi_1(0)}(0))`$ |
| $`f\cdot\omega`$ | $`\psi_0(\Omega_\Omega+1)`$ | `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,0,0)` | $`\widehat\psi(\Omega\cdot f+\omega)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(\widehat\psi_1(0)\cdot f)))`$ |
| $`\varepsilon_{f+1}`$ | $`\psi_0(\Omega_\Omega+\Omega)`$ | `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)` | $`\widehat\psi(\Omega^2+f)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(0)\cdot f+\widehat\psi_1(0)\cdot \widehat\psi_1(0)))`$ |
| $`\zeta_{f+1}`$ | $`\psi_0(\Omega_\Omega+\Omega^2)`$ | `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,1,0)` | $`\widehat\psi(\Omega^2+\Omega+f)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(0)\cdot f+\widehat\psi_1(0)\cdot \widehat\psi_1(1)))`$ |
| $`\Gamma_{f+1}`$ | $`\psi_0(\Omega_\Omega+\Omega^\Omega)`$ | `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,1,0)(3,1,0)` | $`\widehat\psi(\Omega^2\cdot 2+f)`$ | $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(0)\cdot f+\widehat\psi_1(0)\cdot \widehat\psi_1(\widehat\psi_1(0))))`$ |
| — | $`\psi_0(\Omega_{\Omega_2})`$ | `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,2,0)` | $`\widehat\psi(\Omega^{f+\omega})\lt x`$ | 併用　$`\psi_0(\widehat\psi_{\widehat\psi_2(0)}(0))`$ |
| — | $`\psi_0(\Omega_{\Omega_\omega})`$ | `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\Omega_2})+\omega})\lt x`$ | 併用　$`\psi_0(\widehat\psi_{\widehat\psi_{\widehat\psi_0(\widehat\psi_1(0))}(0)}(0))`$ |
| — | $`\psi_0(\Omega_{\Omega_\Omega})`$ | `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\Omega_\omega})+\omega})\lt x`$ | 併用　$`\psi_0(\widehat\psi_{\widehat\psi_{\widehat\psi_1(0)}(0)}(0))`$ |
| — | $`\psi_0(\Omega_{\Omega_{\Omega_\Omega}})`$ | `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\Omega_\Omega})+\omega})\lt x`$ | 併用　$`\psi_0(\widehat\psi_{\widehat\psi_{\widehat\psi_{\widehat\psi_1(0)}(0)}(0)}(0))`$ |
| $`\mathrm{SRO}`$ | $`\psi(\Omega_{\Omega_{\Omega_{\ddots}}})`$ | `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(2,0,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\Omega_{\Omega_\Omega}})+\omega})\lt \mathrm{SRO}`$ | 併用　$`\psi(\widehat\psi_{\widehat\psi_{\widehat\psi_{\ddots}(0)}(0)}(0))`$ |

最後の行は[端点](https://github.com/koteitan/trio/blob/main/ebp2bms/proof/ja/tss.md#標準トリオ数列) $`S`$ である。3 列 `(1,1,1)(2,1,1)(3,1,0)` を $`D`$ と書くと、$`S[n]`$ は `(0,0,0)` の後に $`D`$ を $`n`$ 回並べたものになる。例えば $`S[1],S[2],S[3]`$ の値は順に

```math
\psi_0(\Omega_\Omega),\qquad
\psi_0(\Omega_{\Omega_\Omega}),\qquad
\psi_0(\Omega_{\Omega_{\Omega_\Omega}}).
```

$`a_0=1`$、$`a_{n+1}=\Omega_{a_n}`$ とすると、$`n\ge 1`$ で $`S[n]`$ の値は $`\psi_0(\Omega_{a_n})`$ となる。表の最終行はこの列の上限を表す。右端の $`\ddots`$ も、有限段階で $`\Omega_u`$ を $`\widehat\psi_u(0)`$ に置き換えてから同じ極限を取る記法である。SRO 自身は有限の標準項に含めない。

拡張 Buchholz の式と行列は [`ebp2bms` の Python 版](https://github.com/koteitan/trio/blob/main/ebp2bms/python/README-ja.md)で双方向に照合した。SRO だけは端点として別に扱った。

## SRO を超える例

最初の 5 行は、前の行からの増加幅と、有限反映による上界を示す。$`x_0=\mathrm{SRO}`$、$`x_1,\ldots,x_5`$ は表の各行列の順序型とする。各上界の引数は行列の列数と親関係から決まる。右端はすべて下界である。最後の 2 行では、指数の末尾を $`\omega`$ から $`\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(0)))=\omega^{\omega^\omega}`$ に増やした。拡張 Buchholz 欄の「—」は [`ebp2bms` の変換範囲](https://github.com/koteitan/trio/blob/main/ebp2bms/README-ja.md)を超えることを表す。

| 順序数 | 拡張 Buchholz | BMS | BMSOCF による評価 | 添字付き $`\widehat\psi_v`$ による式 |
| --- | --- | --- | --- | --- |
| $`x_1`$ | — | `(0,0,0)(1,1,1)(2,2,0)` | $`x_0\cdot\omega^\omega\lt x_1\le\widehat\psi(A(3,\{01\}))`$ | $`x_0\cdot \widehat\psi_0(\widehat\psi_1(\widehat\psi_1(0)))\lt x_1`$ |
| $`x_2`$ | — | `(0,0,0)(1,1,1)(2,2,1)` | $`x_1\cdot\omega^\omega\lt x_2\le\widehat\psi(A(3,\{01,02\}))`$ | $`x_1\cdot \widehat\psi_0(\widehat\psi_1(\widehat\psi_1(0)))\lt x_2`$ |
| $`x_3`$ | — | `(0,0,0)(1,1,1)(2,2,2)` | $`x_2\cdot\omega^\omega\lt x_3\le\widehat\psi(A(3,E_3))`$ | $`x_2\cdot \widehat\psi_0(\widehat\psi_1(\widehat\psi_1(0)))\lt x_3`$ |
| $`x_4`$ | — | `(0,0,0)(1,1,1)(2,2,2)(3,3,3)` | $`x_3\cdot\omega^\omega\lt x_4\le\widehat\psi(A(4,E_4))`$ | $`x_3\cdot \widehat\psi_0(\widehat\psi_1(\widehat\psi_1(0)))\lt x_4`$ |
| $`x_5`$ | — | `(0,0,0)(1,1,1)(2,2,2)(3,3,3)(4,4,4)` | $`x_4\cdot\omega^\omega\lt x_5\le\widehat\psi(A(5,E_5))`$ | $`x_4\cdot \widehat\psi_0(\widehat\psi_1(\widehat\psi_1(0)))\lt x_5`$ |
| $`p_2`$ | — | `(0,0,0,0)(1,1,1,1)` | $`\widehat\psi(\Omega^{x_5+\omega})\lt p_2\le\widehat\psi(A_4)`$ | $`\widehat\psi_0(\widehat\psi_1(0)^{x_5+\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(0)))})\lt p_2`$ |
| $`p_3`$ | — | `(0,0,0,0,0)(1,1,1,1,1)` | $`\widehat\psi(\Omega^{p_2+\omega})\lt p_3\le\widehat\psi(A_5)`$ | $`\widehat\psi_0(\widehat\psi_1(0)^{p_2+\widehat\psi_0(\widehat\psi_1(\widehat\psi_2(0)))})\lt p_3`$ |

例えば最初の 3 行では、第 3 成分が 0、1、2 と変わると、列 2 の第 3 行の親は「なし」、列 0、列 1 と変わる。最後の場合は列 0 も祖先になる。これを次の引数に反映した。

- $`E_w=\{(i,j)\mid 0\le i\lt j\lt w\}`$ とし、表では辺 $`(i,j)`$ を $`ij`$ と略した。
- $`A(w,E)`$ は幅 $`w`$、初期辺が順に $`E_w,E_w,E`$ の 3 層図式を使う。$`A_h`$ は幅 2、全層の初期辺が $`E_2`$ の $`h`$ 層図式を使う。
- いずれも該当する図式のうち[符号](01-def.md#図式と証明の符号)が最小のものを選ぶ。その図式を先頭に置き、書き込みを空欄にしてそこで止めた位置より前の[順序型](01-def.md#3-崩壊関数)が引数である。

最後の 2 行は $`p_i=\lvert\Pi^1_i\text{-}\mathrm{CA}_0\rvert`$ と正確に分かる。これは $`i+1`$ 行以下の生成行列全体の順序型である（[hzyhhzy の `pto_eq_seedRank`](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/dc3aa06557e77eb90bf8f961693a00182fc169a3/bms-bounds/Forest.lean#L90-L93)）。[上下界の証明](04-calculation.md#sro-を超える例の計算)は別ページに記す。

## BM4 全体の順序型

SRO は上のトリオ数列の端点である。行数の制限を外した BM4 全体の順序型は、[主定理](03-lower.md#主定理と帰結)により次のようになる。$`A`$ は[崩壊前の順序](01-def.md#2-崩壊前の順序)から最大元を除いた順序型である。

```math
A=\sum_{h\lt\omega}\mathrm{otp}(T_h(\Omega)),\qquad
\widehat\psi(A)=\lvert Z_2\rvert.
```

## BMSOCF 欄の読み方

[8 節の最初の区間の計算](05-indexed.md#最初の区間の計算)から、$`x\lt\Omega\cdot\omega`$ なら $`\widehat\psi_1(x)=\Omega+x`$ である。右端の欄では、引数の先頭の $`\Omega`$ を一つずつこの式で置き換えた。

```math
\begin{aligned}
\omega &= \widehat\psi_0(\widehat\psi_1(0)),\cr
\omega^2 &= \widehat\psi(\Omega+\omega)
          = \widehat\psi_0(\widehat\psi_1(\omega))
          = \widehat\psi_0(\widehat\psi_1(\widehat\psi_0(\widehat\psi_1(0)))),\cr
\omega^\omega &= \widehat\psi(\Omega+\Omega)
          = \widehat\psi_0(\widehat\psi_1(\widehat\psi_1(0))),\cr
\omega^{\omega^\omega} &= \widehat\psi(\Omega\cdot\omega)
          = \widehat\psi_0(\widehat\psi_1(\widehat\psi_2(0))).
\end{aligned}
```

引数が大きくなると崩壊値が小さくなることもある。例えば $`\omega\lt\Omega`$ だが、$`\widehat\psi(\omega)=\omega+1\gt\omega=\widehat\psi(\Omega)`$ である。

### ε 数から Γ 数までの式

$`\varepsilon_0,\zeta_0,\Gamma_0`$ の引数は、順に $`\Omega^2`$、$`\Omega^2+\Omega=\Omega\cdot(\Omega+1)`$、$`\Omega^2\cdot 2=\Omega\cdot(\Omega+\Omega)`$ である。この三つのいずれかを $`t`$ とすると、添字 1 と 2 で次のように引数を増やせる。

```math
\widehat\psi_1(t)=t+1,\qquad
\widehat\psi_1(\widehat\psi_2(t))=t+\omega.
```

最初の等式は $`\Omega+t=t`$ と [8 節の式](05-indexed.md#最初の区間の計算)から従う。二つ目では、まず $`t\lt\Omega_2`$ なので $`\widehat\psi_2(t)=\Omega_2+t`$ となる。

<details>
<summary>二つ目の等式の証明</summary>

$`\widehat\psi_1`$ の最初の区間の後に残る候補は、$`\Omega\cdot\omega`$ 以上の極限順序数である。実際、$`\Omega\cdot\omega`$ が最初の候補で、それ以上の $`b`$ は $`\Omega+1+b=b`$ を満たす。従ってすべての $`y\lt b`$ に対して $`\max\{\Omega+1+y,y+1\}\lt b`$ となる条件は、$`b`$ が極限順序数であることと同値である。

次の区間では空欄の値が $`\Omega\cdot\omega`$ であり、書き込み $`y`$ の位置は $`\Omega_2+1+y`$ である。$`y\lt t`$ なら

```math
\widehat\psi_1(\Omega_2+1+y)
\le \Omega\cdot\omega+\omega\cdot(y+1)
\lt t.
```

中央の式は $`y`$ を超える極限順序数で、$`y`$ について真に増加するため、帰納的に候補になる。右の不等式は $`y+1\lt t`$ と $`\Omega\cdot\omega+\omega\cdot t=t`$ から従う。従って書き込み $`t`$ の位置 $`\Omega_2+1+t=\Omega_2+t`$ では、$`t`$ を超える最小の極限順序数 $`t+\omega`$ が選ばれる。

</details>

### 既出の値を引数に使う行

$`a=b,c,d,e,f`$ のいずれかとする。これらは可算な ε 数である。$`u=\Omega\cdot a`$ とし、$`t`$ は上の三つの引数の一つとする。右端の式は次の等式を使っている。

```math
\begin{aligned}
\widehat\psi_1(\widehat\psi_2(u)) &= u+\omega, \cr
\widehat\psi_1(\widehat\psi_2(\widehat\psi_2(u))) &= u+\omega^\omega, \cr
\widehat\psi_1(\widehat\psi_2(0)\cdot a+t)&=t+a.
\end{aligned}
```

<details>
<summary>後ろに付く項が決まる理由</summary>

$`K=\Omega_2`$ とすると、左辺の $`\widehat\psi_1`$ の引数は順に $`K+u,\ K\cdot 2+u,\ K\cdot a+t`$ である。[8 節の候補集合](05-indexed.md#非可算の倍数を入れる場合)により、この三つの区間の先頭で残る候補は順に

- $`\Omega\cdot\omega`$ 以上の $`\omega`$ の倍数
- $`\Omega\cdot\omega^2`$ 以上の $`\omega^\omega`$ の倍数
- $`\Omega\cdot a`$ 以上の $`a`$ の倍数

である。最後の行では $`\omega\cdot a=a`$ なので、長さ $`K\cdot\omega+1`$ の部分を $`a`$ 個通過した直後に次の区間が始まる。最初の書き込みは $`a`$ で、候補より小さい。

下限を $`h`$、倍数の単位を $`m`$、区間内の位置を $`z`$（順に $`u,u,t`$）とする。いずれも $`h+m\cdot z=z`$ である。$`y\lt z`$ での書き込み $`y`$ に対しては $`h+m\cdot(y+1)\lt z`$ が候補になる。従って位置 $`1+z=z`$ で初めて $`z`$ を超える最小の候補 $`z+m`$ を取る。

</details>

### 添字 0 だけを使う場合の制約

ここでは自然数と $`\Omega`$ を定数とし、崩壊関数を $`\widehat\psi_0`$ に限る。

$`\Omega\cdot 2`$ は $`\Omega+\Omega`$ と書ける。一方、次の 2 例では、有限回の加法や乗法に限界がある。

- **乗法**　$`\omega^{\omega^\omega}=\widehat\psi(\Omega\cdot\omega)`$。自然数、$`\Omega`$、$`\widehat\psi`$、加法だけで作る有限の式はすべて $`\Omega\cdot\omega`$ 未満である。$`\widehat\psi`$ の値は常に可算で、有限和には $`\Omega`$ が有限個しか現れないからである。
- **べき乗**　$`\mathrm{SVO}=\widehat\psi(\Omega^\omega)`$。乗法を加えても、有限の式はすべて $`\Omega^\omega`$ 未満である。各式はある有限の $`n`$ で $`\Omega^n`$ 未満に抑えられ、積を取っても指数は有限のままである。

どちらの例でも、[崩壊関数の単射性](01-def.md#項と比較)から、同じ値を与える別の引数はない。また $`\omega^{\omega^\omega}`$ 未満の二つの順序数の和はその値に届かず、SVO 未満の二つの順序数の和も積も SVO に届かない。従って、最後に加法や乗法を使っても、それぞれの制限の下でこの二つの値は作れない。

[引数の区切りと各行の計算・証明へ →](04-calculation.md)
