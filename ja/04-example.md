[← Back](../README-ja.md)

# 7. BMS と BMSOCF の対応例

$`\Omega=\omega_1`$ を最小の非可算順序数とする。BMSOCF 欄には、[3 節](01-def.md#3-崩壊関数)の順序数を引数に取る崩壊関数 $`\widehat\psi=\widehat\psi_{\mathrm{FR}}`$ を使う。引数は崩壊前の順序でその位置より前にある部分の順序型である。BMS の `()` は空行列を表す。

下付きの $`\psi_0`$ は [`ebp2bms` の拡張 Buchholz の崩壊関数](https://github.com/koteitan/trio/blob/main/ebp2bms/proof/ja/psi.md)である。$`\Omega_\alpha=\psi_\alpha(0)`$、$`\Omega=\Omega_1`$ と書く。例えば $`\varepsilon_0`$ では、二つの関数に渡す引数が異なる。

```math
\varepsilon_0=\psi_0(\Omega)=\widehat\psi(\Omega^2).
```

[0 から Γ 数まで](#0-から-γ-数まで) | [Γ 数から SRO まで](#γ-数から-sro-まで) | [SRO を超える例](#sro-を超える例) | [BMSOCF 欄の読み方](#bmsocf-欄の読み方)

右端の欄では、自然数と $`\Omega`$ から $`\widehat\psi`$ と加法で式を作り、[必要なところ](#乗法とべき乗が必要になるところ)で乗法やべき乗を使う。右端の「—」は、これらだけを使った式を示していないことを表す。

## 0 から Γ 数まで

| 順序数 | 拡張 Buchholz | BMS | BMSOCF | 自然数と $`\Omega`$ からの式 |
| --- | --- | --- | --- | --- |
| $`0`$ | $`0`$ | `()` | $`\widehat\psi(0)`$ | $`0`$ |
| $`1`$ | $`\psi_0(0)`$ | `(0)` | $`\widehat\psi(1)`$ | $`1`$ |
| $`2`$ | $`\psi_0(0)\cdot 2`$ | `(0)(0)` | $`\widehat\psi(2)`$ | $`2`$ |
| $`3`$ | $`\psi_0(0)\cdot 3`$ | `(0)(0)(0)` | $`\widehat\psi(3)`$ | $`3`$ |
| $`\omega`$ | $`\psi_0(1)`$ | `(0)(1)` | $`\widehat\psi(\Omega)`$ | $`\widehat\psi(\Omega)`$ |
| $`\omega+1`$ | $`\psi_0(1)+1`$ | `(0)(1)(0)` | $`\widehat\psi(\omega)`$ | $`\widehat\psi(\widehat\psi(\Omega))`$ |
| $`\omega+2`$ | $`\psi_0(1)+2`$ | `(0)(1)(0)(0)` | $`\widehat\psi(\omega+1)`$ | $`\widehat\psi(\widehat\psi(\widehat\psi(\Omega)))`$ |
| $`\omega\cdot 2`$ | $`\psi_0(1)\cdot 2`$ | `(0)(1)(0)(1)` | $`\widehat\psi(\Omega+1)`$ | $`\widehat\psi(\Omega+1)`$ |
| $`\omega\cdot 3`$ | $`\psi_0(1)\cdot 3`$ | `(0)(1)(0)(1)(0)(1)` | $`\widehat\psi(\Omega+2)`$ | $`\widehat\psi(\Omega+2)`$ |
| $`\omega^2`$ | $`\psi_0(2)`$ | `(0)(1)(1)` | $`\widehat\psi(\Omega+\omega)`$ | $`\widehat\psi(\Omega+\widehat\psi(\Omega))`$ |
| $`\omega^2+\omega`$ | $`\psi_0(2)+\omega`$ | `(0)(1)(1)(0)(1)` | $`\widehat\psi(\Omega+\omega+1)`$ | $`\widehat\psi(\Omega+\widehat\psi(\Omega)+1)`$ |
| $`\omega^3`$ | $`\psi_0(3)`$ | `(0)(1)(1)(1)` | $`\widehat\psi(\Omega+\omega^2)`$ | $`\widehat\psi(\Omega+\widehat\psi(\Omega+\widehat\psi(\Omega)))`$ |
| $`\omega^\omega`$ | $`\psi_0(\omega)`$ | `(0)(1)(2)` | $`\widehat\psi(\Omega\cdot 2)`$ | $`\widehat\psi(\Omega+\Omega)`$ |
| $`\omega^\omega\cdot 2`$ | $`\psi_0(\omega)\cdot 2`$ | `(0)(1)(2)(0)(1)(2)` | $`\widehat\psi(\Omega\cdot 2+1)`$ | $`\widehat\psi(\Omega+\Omega+1)`$ |
| $`\omega^{\omega+1}`$ | $`\psi_0(\omega+1)`$ | `(0)(1)(2)(1)` | $`\widehat\psi(\Omega\cdot 2+\omega)`$ | $`\widehat\psi(\Omega+\Omega+\widehat\psi(\Omega))`$ |
| $`\omega^{\omega\cdot 2}`$ | $`\psi_0(\omega\cdot 2)`$ | `(0)(1)(2)(1)(2)` | $`\widehat\psi(\Omega\cdot 2+\omega^\omega)`$ | $`\widehat\psi(\Omega+\Omega+\widehat\psi(\Omega+\Omega))`$ |
| $`\omega^{\omega^2}`$ | $`\psi_0(\omega^2)`$ | `(0)(1)(2)(2)` | $`\widehat\psi(\Omega\cdot 3)`$ | $`\widehat\psi(\Omega+\Omega+\Omega)`$ |
| $`\omega^{\omega^3}`$ | $`\psi_0(\omega^3)`$ | `(0)(1)(2)(2)(2)` | $`\widehat\psi(\Omega\cdot 4)`$ | $`\widehat\psi(\Omega+\Omega+\Omega+\Omega)`$ |
| $`\omega^{\omega^\omega}`$ | $`\psi_0(\omega^\omega)`$ | `(0)(1)(2)(3)` | $`\widehat\psi(\Omega\cdot\omega)`$ | $`\widehat\psi(\Omega\cdot\widehat\psi(\Omega))`$ |
| $`\varepsilon_0`$ | $`\psi_0(\Omega)`$ | `(0,0)(1,1)` | $`\widehat\psi(\Omega^2)`$ | $`\widehat\psi(\Omega\cdot\Omega)`$ |
| $`\varepsilon_0+1`$ | $`\psi_0(\Omega)+1`$ | `(0,0)(1,1)(0,0)` | $`\widehat\psi(\varepsilon_0)`$ | $`\widehat\psi(\widehat\psi(\Omega\cdot\Omega))`$ |
| $`\varepsilon_1`$ | $`\psi_0(\Omega\cdot 2)`$ | `(0,0)(1,1)(1,1)` | $`\widehat\psi(\Omega^2+1)`$ | $`\widehat\psi(\Omega\cdot\Omega+1)`$ |
| $`\varepsilon_\omega`$ | $`\psi_0(\Omega\cdot \omega)`$ | `(0,0)(1,1)(2,0)` | $`\widehat\psi(\Omega^2+\omega)`$ | $`\widehat\psi(\Omega\cdot\Omega+\widehat\psi(\Omega))`$ |
| $`\zeta_0=\varphi_2(0)`$ | $`\psi_0(\Omega^2)`$ | `(0,0)(1,1)(2,1)` | $`\widehat\psi(\Omega^2+\Omega)`$ | $`\widehat\psi(\Omega\cdot\Omega+\Omega)`$ |
| $`\zeta_1`$ | $`\psi_0(\Omega^2\cdot 2)`$ | `(0,0)(1,1)(2,1)(1,1)(2,1)` | $`\widehat\psi(\Omega^2+\Omega+1)`$ | $`\widehat\psi(\Omega\cdot\Omega+\Omega+1)`$ |
| $`\zeta_\omega`$ | $`\psi_0(\Omega^2\cdot \omega)`$ | `(0,0)(1,1)(2,1)(2,0)` | $`\widehat\psi(\Omega^2+\Omega+\omega)`$ | $`\widehat\psi(\Omega\cdot\Omega+\Omega+\widehat\psi(\Omega))`$ |
| $`\eta_0=\varphi_3(0)`$ | $`\psi_0(\Omega^3)`$ | `(0,0)(1,1)(2,1)(2,1)` | $`\widehat\psi(\Omega^2+\Omega\cdot 2)`$ | $`\widehat\psi(\Omega\cdot\Omega+\Omega+\Omega)`$ |
| $`\varphi_\omega(0)`$ | $`\psi_0(\Omega^\omega)`$ | `(0,0)(1,1)(2,1)(3,0)` | $`\widehat\psi(\Omega^2+\Omega\cdot\omega)`$ | $`\widehat\psi(\Omega\cdot\Omega+\Omega\cdot\widehat\psi(\Omega))`$ |
| $`\Gamma_0`$ | $`\psi_0(\Omega^\Omega)`$ | `(0,0)(1,1)(2,1)(3,1)` | $`\widehat\psi(\Omega^2\cdot 2)`$ | $`\widehat\psi(\Omega\cdot(\Omega+\Omega))`$ |
| $`\Gamma_1`$ | $`\psi_0(\Omega^\Omega\cdot 2)`$ | `(0,0)(1,1)(2,1)(3,1)(1,1)(2,1)(3,1)` | $`\widehat\psi(\Omega^2\cdot 2+1)`$ | $`\widehat\psi(\Omega\cdot(\Omega+\Omega)+1)`$ |
| $`\Gamma_\omega`$ | $`\psi_0(\Omega^\Omega\cdot \omega)`$ | `(0,0)(1,1)(2,1)(3,1)(2,0)` | $`\widehat\psi(\Omega^2\cdot 2+\omega)`$ | $`\widehat\psi(\Omega\cdot(\Omega+\Omega)+\widehat\psi(\Omega))`$ |

## Γ 数から SRO まで

ここからは [`ebp2bms` の対応表](https://github.com/koteitan/trio/blob/main/ebp2bms/sheet/0/README.md)に合わせ、順序数を拡張 Buchholz の式で書く。トリオ数列は BMS の各列を 3 成分で書いたものである。例えば `(0,0)(1,1)` と `(0,0,0)(1,1,0)` は同じ順序数を表す。

順序数欄の「—」は、拡張 Buchholz の式とは別の名前を付けていないことを表す。$`b=\psi_0(\Omega_\omega)`$ はペア数列の上限である。

### ペア数列の上限まで

以下では BMSOCF 欄に等式と下界を区別して書く。$`x`$ をその行の順序数とし、$`F(a)=\widehat\psi(\Omega^{a+\omega})`$ と置く。例えば BHO の行は

```math
\mathrm{LVO}\lt \widehat\psi(\Omega^{\mathrm{LVO}+\omega})\lt\mathrm{BHO}
```

を意味する。下界の引数には、それより小さい既出の順序数を使う。これらの行で等式が得にくい理由は[単射性と引数の制約](#単射性と引数の制約)で説明する。

| 順序数 | 拡張 Buchholz | トリオ数列 | BMSOCF | 自然数と $`\Omega`$ からの式 |
| --- | --- | --- | --- | --- |
| $`\Gamma_0`$ | $`\psi_0(\Omega^\Omega)`$ | `(0,0,0)(1,1,0)(2,1,0)(3,1,0)` | $`\widehat\psi(\Omega^2\cdot 2)`$ | $`\widehat\psi(\Omega\cdot(\Omega+\Omega))`$ |
| $`\varphi(1,1,0)`$ | $`\psi_0(\Omega^{\Omega+1})`$ | `(0,0,0)(1,1,0)(2,1,0)(3,1,0)(2,1,0)` | $`\widehat\psi(\Omega^2\cdot 2+\Omega)`$ | $`\widehat\psi(\Omega\cdot(\Omega+\Omega)+\Omega)`$ |
| $`\varphi(2,0,0)`$ | $`\psi_0(\Omega^{\Omega\cdot 2})`$ | `(0,0,0)(1,1,0)(2,1,0)(3,1,0)(2,1,0)(3,1,0)` | $`\widehat\psi(\Omega^2\cdot 3)`$ | $`\widehat\psi(\Omega\cdot(\Omega+\Omega+\Omega))`$ |
| $`\varphi(1,0,0,0)`$ | $`\psi_0(\Omega^{\Omega^2})`$ | `(0,0,0)(1,1,0)(2,1,0)(3,1,0)(3,1,0)` | $`\widehat\psi(\Omega^3)`$ | $`\widehat\psi(\Omega\cdot\Omega\cdot\Omega)`$ |
| $`\mathrm{SVO}`$ | $`\psi_0(\Omega^{\Omega^\omega})`$ | `(0,0,0)(1,1,0)(2,1,0)(3,1,0)(4,0,0)` | $`\widehat\psi(\Omega^\omega)`$ | $`\widehat\psi(\Omega^{\widehat\psi(\Omega)})`$ |
| $`\mathrm{LVO}`$ | $`\psi_0(\Omega^{\Omega^\Omega})`$ | `(0,0,0)(1,1,0)(2,1,0)(3,1,0)(4,1,0)` | $`\widehat\psi(\Omega^{\mathrm{SVO}+\omega})\lt \mathrm{LVO}`$ | — |
| $`\mathrm{BHO}`$ | $`\psi_0(\Omega_2)`$ | `(0,0,0)(1,1,0)(2,2,0)` | $`\widehat\psi(\Omega^{\mathrm{LVO}+\omega})\lt \mathrm{BHO}`$ | — |
| — | $`\psi_0(\Omega_3)`$ | `(0,0,0)(1,1,0)(2,2,0)(3,3,0)` | $`\widehat\psi(\Omega^{\mathrm{BHO}+\omega})\lt x`$ | — |
| — | $`\psi_0(\Omega_4)`$ | `(0,0,0)(1,1,0)(2,2,0)(3,3,0)(4,4,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_3)+\omega})\lt x`$ | — |
| $`b`$ | $`\psi_0(\Omega_\omega)`$ | `(0,0,0)(1,1,1)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_4)+\omega})\lt b`$ | — |

$`\psi_0(\Omega_\omega)`$ がペア数列の上限で、ここで初めて第 3 成分に 1 が現れる。SVO と LVO はそれぞれ小・大 Veblen 順序数、BHO は Bachmann–Howard 順序数である。

### 第 3 成分を使う例

$`\Omega_\omega^2`$ は $`\Omega_\omega`$ の二乗であり、$`\Omega_{\omega^2}`$ は添字が $`\omega^2`$ の順序数である。トリオ数列でもこの二つの形は異なる。

$`c`$ の行の上界には、幅 3 で 3 層とも初期辺が $`\{(0,1),(0,2)\}`$ の図式を使う。$`B`$ はこの図式に対する[空欄の位置の順序型](#sro-を超える例)である。3 列目の親が全ての行で先頭列なので、[6 節](03-lower.md)からこの上界が得られる。

同じ接頭辞を持つ行をまとめた。例えば $`c`$ の行列に `(1,1,0)` を付けると $`c`$ の次の $`\varepsilon`$ 数になり、さらに `(2,1,0)` を付けると $`c`$ の次の $`\zeta`$ 数になる。[計算の根拠](#大きな引数の計算)は $`b,c,d,e,f`$ に共通である。

| 順序数 | 拡張 Buchholz | トリオ数列 | BMSOCF | 自然数と $`\Omega`$ からの式 |
| --- | --- | --- | --- | --- |
| $`b\cdot\omega`$ | $`\psi_0(\Omega_\omega+1)`$ | `(0,0,0)(1,1,1)(1,0,0)` | $`\widehat\psi(\Omega\cdot b+\omega)`$ | — |
| $`b\cdot\omega^\omega`$ | $`\psi_0(\Omega_\omega+\omega)`$ | `(0,0,0)(1,1,1)(1,0,0)(2,0,0)` | $`\widehat\psi(\Omega\cdot b+\omega^\omega)`$ | — |
| $`\varepsilon_{b+1}`$ | $`\psi_0(\Omega_\omega+\Omega)`$ | `(0,0,0)(1,1,1)(1,1,0)` | $`\widehat\psi(\Omega^2+b)`$ | — |
| $`\zeta_{b+1}`$ | $`\psi_0(\Omega_\omega+\Omega^2)`$ | `(0,0,0)(1,1,1)(1,1,0)(2,1,0)` | $`\widehat\psi(\Omega^2+\Omega+b)`$ | — |
| $`\Gamma_{b+1}`$ | $`\psi_0(\Omega_\omega+\Omega^\Omega)`$ | `(0,0,0)(1,1,1)(1,1,0)(2,1,0)(3,1,0)` | $`\widehat\psi(\Omega^2\cdot 2+b)`$ | — |
| $`c`$ | $`\psi_0(\Omega_\omega\cdot 2)`$ | `(0,0,0)(1,1,1)(1,1,1)` | $`\Gamma_{b+1}\lt\widehat\psi(\Omega^{b+\omega})\lt c\le\widehat\psi(B)`$ | — |
| $`c\cdot\omega`$ | $`\psi_0(\Omega_\omega\cdot 2+1)`$ | `(0,0,0)(1,1,1)(1,1,1)(1,0,0)` | $`\widehat\psi(\Omega\cdot c+\omega)`$ | — |
| $`\varepsilon_{c+1}`$ | $`\psi_0(\Omega_\omega\cdot 2+\Omega)`$ | `(0,0,0)(1,1,1)(1,1,1)(1,1,0)` | $`\widehat\psi(\Omega^2+c)`$ | — |
| $`\zeta_{c+1}`$ | $`\psi_0(\Omega_\omega\cdot 2+\Omega^2)`$ | `(0,0,0)(1,1,1)(1,1,1)(1,1,0)(2,1,0)` | $`\widehat\psi(\Omega^2+\Omega+c)`$ | — |
| $`\Gamma_{c+1}`$ | $`\psi_0(\Omega_\omega\cdot 2+\Omega^\Omega)`$ | `(0,0,0)(1,1,1)(1,1,1)(1,1,0)(2,1,0)(3,1,0)` | $`\widehat\psi(\Omega^2\cdot 2+c)`$ | — |
| $`d`$ | $`\psi_0(\Omega_\omega^2)`$ | `(0,0,0)(1,1,1)(2,1,0)(1,1,1)` | $`\widehat\psi(\Omega^{c+\omega})\lt d`$ | — |
| $`d\cdot\omega`$ | $`\psi_0(\Omega_\omega^2+1)`$ | `(0,0,0)(1,1,1)(2,1,0)(1,1,1)(1,0,0)` | $`\widehat\psi(\Omega\cdot d+\omega)`$ | — |
| $`\varepsilon_{d+1}`$ | $`\psi_0(\Omega_\omega^2+\Omega)`$ | `(0,0,0)(1,1,1)(2,1,0)(1,1,1)(1,1,0)` | $`\widehat\psi(\Omega^2+d)`$ | — |
| $`\zeta_{d+1}`$ | $`\psi_0(\Omega_\omega^2+\Omega^2)`$ | `(0,0,0)(1,1,1)(2,1,0)(1,1,1)(1,1,0)(2,1,0)` | $`\widehat\psi(\Omega^2+\Omega+d)`$ | — |
| $`\Gamma_{d+1}`$ | $`\psi_0(\Omega_\omega^2+\Omega^\Omega)`$ | `(0,0,0)(1,1,1)(2,1,0)(1,1,1)(1,1,0)(2,1,0)(3,1,0)` | $`\widehat\psi(\Omega^2\cdot 2+d)`$ | — |
| — | $`\psi_0(\Omega_\omega^{\Omega_\omega})`$ | `(0,0,0)(1,1,1)(2,1,0)(3,1,0)(1,1,1)` | $`\widehat\psi(\Omega^{d+\omega})\lt x`$ | — |
| — | $`\psi_0(\Omega_{\omega+1})`$ | `(0,0,0)(1,1,1)(2,1,0)(3,2,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_\omega^{\Omega_\omega})+\omega})\lt x`$ | — |
| — | $`\psi_0(\Omega_{\omega+2})`$ | `(0,0,0)(1,1,1)(2,1,0)(3,2,0)(4,3,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\omega+1})+\omega})\lt x`$ | — |
| — | $`\psi_0(\Omega_{\omega\cdot 2})`$ | `(0,0,0)(1,1,1)(2,1,0)(3,2,1)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\omega+2})+\omega})\lt x`$ | — |
| $`e`$ | $`\psi_0(\Omega_{\omega^2})`$ | `(0,0,0)(1,1,1)(2,1,1)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\omega\cdot 2})+\omega})\lt e`$ | — |
| $`e\cdot\omega`$ | $`\psi_0(\Omega_{\omega^2}+1)`$ | `(0,0,0)(1,1,1)(2,1,1)(1,0,0)` | $`\widehat\psi(\Omega\cdot e+\omega)`$ | — |
| $`\varepsilon_{e+1}`$ | $`\psi_0(\Omega_{\omega^2}+\Omega)`$ | `(0,0,0)(1,1,1)(2,1,1)(1,1,0)` | $`\widehat\psi(\Omega^2+e)`$ | — |
| $`\zeta_{e+1}`$ | $`\psi_0(\Omega_{\omega^2}+\Omega^2)`$ | `(0,0,0)(1,1,1)(2,1,1)(1,1,0)(2,1,0)` | $`\widehat\psi(\Omega^2+\Omega+e)`$ | — |
| $`\Gamma_{e+1}`$ | $`\psi_0(\Omega_{\omega^2}+\Omega^\Omega)`$ | `(0,0,0)(1,1,1)(2,1,1)(1,1,0)(2,1,0)(3,1,0)` | $`\widehat\psi(\Omega^2\cdot 2+e)`$ | — |
| — | $`\psi_0(\Omega_{\omega^3})`$ | `(0,0,0)(1,1,1)(2,1,1)(2,1,1)` | $`\widehat\psi(\Omega^{e+\omega})\lt x`$ | — |
| — | $`\psi_0(\Omega_{\omega^\omega})`$ | `(0,0,0)(1,1,1)(2,1,1)(3,0,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\omega^3})+\omega})\lt x`$ | — |
| — | $`\psi_0(\Omega_{\omega^{\omega^\omega}})`$ | `(0,0,0)(1,1,1)(2,1,1)(3,0,0)(4,0,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\omega^\omega})+\omega})\lt x`$ | — |
| — | $`\psi_0(\Omega_{\varepsilon_0})`$ | `(0,0,0)(1,1,1)(2,1,1)(3,0,0)(4,1,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\omega^{\omega^\omega}})+\omega})\lt x`$ | — |
| — | $`\psi_0(\Omega_{\zeta_0})`$ | `(0,0,0)(1,1,1)(2,1,1)(3,0,0)(4,1,0)(5,1,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\varepsilon_0})+\omega})\lt x`$ | — |
| — | $`\psi_0(\Omega_{\Gamma_0})`$ | `(0,0,0)(1,1,1)(2,1,1)(3,0,0)(4,1,0)(5,1,0)(6,1,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\zeta_0})+\omega})\lt x`$ | — |
| — | $`\psi_0(\Omega_{\psi_0(\Omega_2)})`$ | `(0,0,0)(1,1,1)(2,1,1)(3,0,0)(4,1,0)(5,2,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\Gamma_0})+\omega})\lt x`$ | — |
| — | $`\psi_0(\Omega_{\psi_0(\Omega_\omega)})`$ | `(0,0,0)(1,1,1)(2,1,1)(3,0,0)(4,1,1)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\psi_0(\Omega_2)})+\omega})\lt x`$ | — |

### SRO に近づく列

ここでは [`ebp2bms` の対応表](https://github.com/koteitan/trio/blob/main/ebp2bms/sheet/2/README.md)に合わせて、拡張 Buchholz の標準項で表せる可算順序数の上限を SRO と呼ぶ。端点の $`\psi(\Omega_{\Omega_{\Omega_{\ddots}}})`$ では $`\psi_0`$ の添字 0 を省略し、$`\Omega`$ の添字が無限に続くことを $`\ddots`$ で表す。

| 順序数 | 拡張 Buchholz | トリオ数列 | BMSOCF | 自然数と $`\Omega`$ からの式 |
| --- | --- | --- | --- | --- |
| $`f`$ | $`\psi_0(\Omega_\Omega)`$ | `(0,0,0)(1,1,1)(2,1,1)(3,1,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\psi_0(\Omega_\omega)})+\omega})\lt f`$ | — |
| $`f\cdot\omega`$ | $`\psi_0(\Omega_\Omega+1)`$ | `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,0,0)` | $`\widehat\psi(\Omega\cdot f+\omega)`$ | — |
| $`\varepsilon_{f+1}`$ | $`\psi_0(\Omega_\Omega+\Omega)`$ | `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)` | $`\widehat\psi(\Omega^2+f)`$ | — |
| $`\zeta_{f+1}`$ | $`\psi_0(\Omega_\Omega+\Omega^2)`$ | `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,1,0)` | $`\widehat\psi(\Omega^2+\Omega+f)`$ | — |
| $`\Gamma_{f+1}`$ | $`\psi_0(\Omega_\Omega+\Omega^\Omega)`$ | `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,1,0)(3,1,0)` | $`\widehat\psi(\Omega^2\cdot 2+f)`$ | — |
| — | $`\psi_0(\Omega_{\Omega_2})`$ | `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,2,0)` | $`\widehat\psi(\Omega^{f+\omega})\lt x`$ | — |
| — | $`\psi_0(\Omega_{\Omega_\omega})`$ | `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\Omega_2})+\omega})\lt x`$ | — |
| — | $`\psi_0(\Omega_{\Omega_\Omega})`$ | `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\Omega_\omega})+\omega})\lt x`$ | — |
| — | $`\psi_0(\Omega_{\Omega_{\Omega_\Omega}})`$ | `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\Omega_\Omega})+\omega})\lt x`$ | — |
| $`\mathrm{SRO}`$ | $`\psi(\Omega_{\Omega_{\Omega_{\ddots}}})`$ | `(0,0,0)(1,1,1)(2,1,1)(3,1,0)(2,0,0)` | $`\widehat\psi(\Omega^{\psi_0(\Omega_{\Omega_{\Omega_\Omega}})+\omega})\lt \mathrm{SRO}`$ | — |

最後の行は[端点](https://github.com/koteitan/trio/blob/main/ebp2bms/proof/ja/tss.md#標準トリオ数列) $`S`$ である。3 列 `(1,1,1)(2,1,1)(3,1,0)` を $`D`$ と書くと、$`S[n]`$ は `(0,0,0)` の後に $`D`$ を $`n`$ 回並べたものになる。例えば $`S[1],S[2],S[3]`$ の値は順に

```math
\psi_0(\Omega_\Omega),\qquad
\psi_0(\Omega_{\Omega_\Omega}),\qquad
\psi_0(\Omega_{\Omega_{\Omega_\Omega}}).
```

$`a_0=1`$、$`a_{n+1}=\Omega_{a_n}`$ とすると、$`n\ge 1`$ で $`S[n]`$ の値は $`\psi_0(\Omega_{a_n})`$ となる。表の最終行はこの列の上限を表す。SRO 自身は有限の標準項に含めない。

拡張 Buchholz の式と行列は [`ebp2bms` の Python 版](https://github.com/koteitan/trio/blob/main/ebp2bms/python/README-ja.md)で双方向に照合した。SRO だけは端点として別に扱った。

## SRO を超える例

最初の 5 行は、前の行からの増加幅と、有限反映による上界を示す。$`x_0=\mathrm{SRO}`$、$`x_1,\ldots,x_5`$ は表の各行列の順序型とする。各上界の引数は行列の列数と親関係から決まる。拡張 Buchholz 欄の「—」は [`ebp2bms` の変換範囲](https://github.com/koteitan/trio/blob/main/ebp2bms/README-ja.md)を超えることを表す。

| 順序数 | 拡張 Buchholz | BMS | BMSOCF による評価 | 自然数と $`\Omega`$ からの式 |
| --- | --- | --- | --- | --- |
| $`x_1`$ | — | `(0,0,0)(1,1,1)(2,2,0)` | $`x_0\cdot\omega^\omega\lt x_1\le\widehat\psi(A(3,\{01\}))`$ | — |
| $`x_2`$ | — | `(0,0,0)(1,1,1)(2,2,1)` | $`x_1\cdot\omega^\omega\lt x_2\le\widehat\psi(A(3,\{01,02\}))`$ | — |
| $`x_3`$ | — | `(0,0,0)(1,1,1)(2,2,2)` | $`x_2\cdot\omega^\omega\lt x_3\le\widehat\psi(A(3,E_3))`$ | — |
| $`x_4`$ | — | `(0,0,0)(1,1,1)(2,2,2)(3,3,3)` | $`x_3\cdot\omega^\omega\lt x_4\le\widehat\psi(A(4,E_4))`$ | — |
| $`x_5`$ | — | `(0,0,0)(1,1,1)(2,2,2)(3,3,3)(4,4,4)` | $`x_4\cdot\omega^\omega\lt x_5\le\widehat\psi(A(5,E_5))`$ | — |
| $`p_2`$ | — | `(0,0,0,0)(1,1,1,1)` | $`\widehat\psi(\Omega^{x_5+\omega})\lt p_2\le\widehat\psi(A_4)`$ | — |
| $`p_3`$ | — | `(0,0,0,0,0)(1,1,1,1,1)` | $`\widehat\psi(\Omega^{p_2+\omega})\lt p_3\le\widehat\psi(A_5)`$ | — |

例えば最初の 3 行では、第 3 成分が 0、1、2 と変わると、列 2 の第 3 行の親は「なし」、列 0、列 1 と変わる。最後の場合は列 0 も祖先になる。これを次の引数に反映した。

- $`E_w=\{(i,j)\mid 0\le i\lt j\lt w\}`$ とし、表では辺 $`(i,j)`$ を $`ij`$ と略した。
- $`A(w,E)`$ は幅 $`w`$、初期辺が順に $`E_w,E_w,E`$ の 3 層図式を使う。$`A_h`$ は幅 2、全層の初期辺が $`E_2`$ の $`h`$ 層図式を使う。
- いずれも該当する図式のうち[符号](01-def.md#図式と証明の符号)が最小のものを選ぶ。その図式を先頭に置き、書き込みを空欄にしてそこで止めた位置より前の[順序型](01-def.md#3-崩壊関数)が引数である。

最後の 2 行は $`p_i=\lvert\Pi^1_i\text{-}\mathrm{CA}_0\rvert`$ と正確に分かる。これは $`i+1`$ 行以下の生成行列全体の順序型である（[hzyhhzy の `pto_eq_seedRank`](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/dc3aa06557e77eb90bf8f961693a00182fc169a3/bms-bounds/Forest.lean#L90-L93)）。[上下界の証明](#sro-を超える例の計算)は下に記す。

## BM4 全体の順序型

SRO は上のトリオ数列の端点である。行数の制限を外した BM4 全体の順序型は、[主定理](03-lower.md#主定理と帰結)により次のようになる。$`A`$ は[崩壊前の順序](01-def.md#2-崩壊前の順序)から最大元を除いた順序型である。

```math
A=\sum_{h\lt\omega}\mathrm{otp}(T_h(\Omega)),\qquad
\widehat\psi(A)=\lvert Z_2\rvert.
```

## BMSOCF 欄の読み方

$`\widehat\psi(\Omega)=\omega`$ を代入し、さらに $`\omega^2`$ の式を $`\omega^3`$ の引数に代入する。

```math
\begin{aligned}
\omega+1 &= \widehat\psi(\omega)
          = \widehat\psi(\widehat\psi(\Omega)),\cr
\omega^2 &= \widehat\psi(\Omega+\omega)
          = \widehat\psi(\Omega+\widehat\psi(\Omega)),\cr
\omega^3 &= \widehat\psi(\Omega+\omega^2)
          = \widehat\psi(\Omega+\widehat\psi(\Omega+\widehat\psi(\Omega))).
\end{aligned}
```

引数が大きくなると崩壊値が小さくなることもある。例えば $`\omega\lt\Omega`$ だが、$`\widehat\psi(\omega)=\omega+1\gt\omega=\widehat\psi(\Omega)`$ である。

### 乗法とべき乗が必要になるところ

$`\Omega\cdot 2`$ は $`\Omega+\Omega`$ と書ける。一方、次の 2 行では、有限回の加法や乗法に限界がある。

- **乗法**　$`\omega^{\omega^\omega}=\widehat\psi(\Omega\cdot\omega)`$。自然数、$`\Omega`$、$`\widehat\psi`$、加法だけで作る有限の式はすべて $`\Omega\cdot\omega`$ 未満である。$`\widehat\psi`$ の値は常に可算で、有限和には $`\Omega`$ が有限個しか現れないからである。
- **べき乗**　$`\mathrm{SVO}=\widehat\psi(\Omega^\omega)`$。乗法を加えても、有限の式はすべて $`\Omega^\omega`$ 未満である。各式はある有限の $`n`$ で $`\Omega^n`$ 未満に抑えられ、積を取っても指数は有限のままである。

どちらの行でも、[崩壊関数の単射性](01-def.md#項と比較)から、同じ値を与える別の引数はない。また $`\omega^{\omega^\omega}`$ 未満の二つの順序数の和はその値に届かず、SVO 未満の二つの順序数の和も積も SVO に届かない。従って、最後に加法や乗法を使っても、それぞれの制限の下でこの二つの値は作れない。

## 引数の区切り

[2 節の順序](01-def.md#語と根の順序)で、空欄の後にすべての可算順序数を並べると、長さは $`1+\Omega=\Omega`$ になる。最初の区間では $`\widehat\psi(0)=0`$、$`\widehat\psi(1+x)=x+1`$ である。次の区間では、まず 0 より大きい極限順序数を小さい順に取る。

```math
\begin{aligned}
\widehat\psi(\Omega)&=\omega,\cr
\widehat\psi(\Omega+1)&=\omega\cdot 2,\cr
\widehat\psi(\Omega+2)&=\omega\cdot 3,\cr
\widehat\psi(\Omega+\omega)&=\omega^2.
\end{aligned}
```

この区間では $`\omega\cdot x=x`$ となる最初の正の $`x`$、すなわち $`\omega^\omega`$ を飛ばす。書き込みが $`x`$ なら崩壊値は $`x`$ を超える必要があるからである。これが次の区間の先頭 $`\widehat\psi(\Omega\cdot 2)`$ に残る。

<details>
<summary>Ω² と Ω²·2 が現れる理由</summary>

[図式の符号](01-def.md#図式と証明の符号)を 0 から 4 まで順に読むと、幅は 0, 0, 1, 1, 0 である。層数は 0 なので、幅 0 からは降下できず、幅 1 からは幅 0 にだけ降下できる。

幅 1 の図式で最初の書き込みを固定する。降下先と証明の組の符号は自然数で、幅 0 の図式の符号だけでも無限にある。従って降下先と証明の組を小さい順に並べると順序型は $`\omega`$ になる。各組に長さ $`\Omega`$ の区間があり、最後に降下前の位置が 1 個ある。書き込みをすべて動かすと、全体の長さは

```math
(\Omega\cdot\omega+1)\cdot\Omega=\Omega^2
```

となる。従って幅 1 の二つの図式の開始位置は $`\Omega\cdot 2`$ と $`\Omega\cdot 2+\Omega^2=\Omega^2`$ で、その次の図式の開始位置は $`\Omega^2\cdot 2`$ である。

</details>

<details>
<summary>ε 数と Γ 数が現れる理由</summary>

先行語に関する[閉包条件](01-def.md#3-崩壊関数)を満たす可算順序数の集合を $`C`$ とする。ここではその元はすべて 0 より大きい極限順序数である。最後の文字のデータを固定し、書き込みを空欄からすべての可算順序数まで動かすと、次に残る候補は

```math
D(C)=\{b\in C\mid \mathrm{otp}(C\cap b)=b\}
```

となる。実際、$`b`$ が残るには、空欄と $`y\lt b`$ のすべてに対して、$`C\cap b`$ から順に異なる値を取る必要がある。逆に順序型が $`b`$ なら、空欄には先頭、$`y`$ には 0 から数えて $`2\cdot y+2`$ 番目を割り当てても $`b`$ 未満に収まる。崩壊関数は各段で最小値を選ぶので、実際の値も $`b`$ 未満に収まる。

次の 2 系列を使う。$`\varphi`$ は $`\varphi_0(x)=\omega^x`$ から始める Veblen 関数とする。

```math
\begin{aligned}
M_\alpha &= \{\omega^{\omega^\alpha}\cdot\xi\mid 0\lt\xi\lt\Omega\},\cr
V_\alpha &= \{\varphi_\alpha(\xi)\mid \xi\lt\Omega\}\qquad(\alpha\ge 1).
\end{aligned}
```

どちらも $`D`$ を 1 回適用すると添字が 1 増え、極限ではそれまでの集合の共通部分を取る。実際、$`D`$ は小さい順に並べる関数の不動点を選ぶ。$`M_\alpha`$ では $`\omega^{\omega^\alpha}\cdot b=b`$ となる条件が、Cantor 標準形の最小の指数が $`\omega^{\alpha+1}`$ 以上という条件に一致する。$`V_\alpha`$ では Veblen 関数の定義による。

最初の $`\Omega`$ の区間の後に残るのは $`M_0`$ で、次の $`\Omega`$ の区間の後には $`M_1`$ が残る。以後、長さ $`\Omega`$ の区間ごとに $`D`$ を 1 回適用する。従って $`n\lt\omega`$ に対し

```math
\begin{aligned}
\widehat\psi(\Omega\cdot(2+n)) &= \min M_{1+n}=\omega^{\omega^{1+n}},\cr
\widehat\psi(\Omega\cdot\omega) &= \min M_\omega=\omega^{\omega^\omega}.
\end{aligned}
```

次に、長さ $`\Omega\cdot\omega+1`$ の区間を $`\Omega`$ 個並べた場合を考える。$`C_\alpha`$ を $`M_\alpha`$ または $`V_\alpha`$ とし、$`C_1`$ から始める。0 から数えて $`i`$ 番目の区間で、先頭から長さ $`\Omega`$ ずつ $`\omega`$ 回進むと、候補は

```math
C_{1+\omega\cdot i}\quad\longrightarrow\quad C_{1+\omega\cdot(i+1)}
```

と進む。ここでは 1 文字目の書き込みを超える範囲だけを考える。直前の区間の末尾で取った最小元や、書き込み以下の値を除いても、最初の $`D`$ の結果は変わらない。実際、書き込みは $`i`$ 以下で、$`\min C_{1+\omega\cdot i}\ge i`$ だから、除くのは高々先頭の 1 個である。極限段では各段で除いた最小元はすでに次の集合に含まれない。

従って $`b`$ が全区間の後に残る条件は、空欄と $`b`$ 未満の書き込みを考えて $`b\in C_{1+\omega\cdot b}`$ となる。

- $`\Omega\cdot 2`$ から $`\Omega^2`$ の直前までは $`b\in M_{1+\omega\cdot b}`$ が残る条件である。このとき $`b\ge\omega^{\omega^{1+\omega\cdot b}}\ge\omega^b\ge b`$ である。逆に $`\omega^b=b`$ なら $`b=\min M_{1+\omega\cdot b}`$ となる。よって残るのは $`\varepsilon`$ 数全体 $`V_1`$ である。
- $`\Omega^2`$ から $`\Omega^2\cdot 2`$ の直前までは $`b\in V_{1+\omega\cdot b}`$ が残る条件である。$`b`$ はすでに $`\varepsilon`$ 数なので $`1+\omega\cdot b=b`$ であり、条件は $`\varphi_b(0)=b`$ と同値である。これが $`\Gamma`$ 数である。

従って $`n\lt\omega`$ に対し

```math
\begin{aligned}
\widehat\psi(\Omega^2+\Omega\cdot n) &= \varphi_{1+n}(0),\cr
\widehat\psi(\Omega^2+\Omega\cdot\omega) &= \varphi_\omega(0),\cr
\widehat\psi(\Omega^2\cdot 2) &= \Gamma_0.
\end{aligned}
```

</details>

## 大きな引数の計算

以下は各行の計算と評価の根拠である。個々の式は Lean で形式化していない。

<details>
<summary>Γ 数から SVO まで</summary>

層数 0 で幅 $`m`$ の図式からは、幅 $`j\lt m`$ の図式にだけ降りられる。どの $`j\lt m`$ に対しても最初の $`j`$ 点と上界 $`c_j`$ を使えばよい。図式の符号を変えられるので、各幅の降下が無限回現れる。

$`\varepsilon`$ 数からなる候補集合 $`C`$ に対し、幅 $`m`$ の図式を一つ通過する操作を $`D_m`$ とする。$`D_0=D`$ として、極限回の反復では共通部分を取ると、

```math
D_{m+1}(C)=\{b\in C\mid b\in D_m^{\,b}(C)\}.
```

実際、最初の書き込みを固定すると、幅 $`m`$ 以下の操作を順に $`\omega`$ 回行う。幅 $`m`$ の操作だけでも無限回現れる。各操作は集合の包含について単調で、$`D_m(C)\subseteq D_j(C)\subseteq C`$（$`j\le m`$）だから、全体の結果は $`D_m^\omega(C)`$ である。先頭の 1 個を除いても $`D_0`$ は変わらず、帰納的に $`D_m`$ も変わらない。従って前節と同じく、$`i`$ 番目の書き込みを処理するときは $`D_m^{\omega\cdot i}(C)`$ から始めてよい。候補 $`b`$ の判定に使う反復回数は $`\omega\cdot b=b`$ となる。

これは[有限変数の Veblen 関数](https://www.cs.bham.ac.uk/~mhe/events/MGS08/notes/proofTheory.pdf#page=22)で、右端を第 0 引数として、操作 $`D_m`$ で第 $`m+1`$ 引数を一つ増やし、それより右の引数を 0 に戻す操作である。実際、$`D_0`$ は列挙関数の不動点を選ぶ。上式は一つ下の操作を $`b`$ 回反復しても残る $`b`$、すなわちその段の対角関数の不動点を選ぶ。

符号 4, 5, 6 の幅は順に 0, 1, 2 である。$`\Gamma`$ 数の集合から始めると各図式を通過した直後の最小元は順に

```math
\varphi(1,1,0),\qquad \varphi(2,0,0),\qquad \varphi(1,0,0,0)
```

となる。区間の長さは幅 $`m`$ について $`\Omega^{m+1}`$ である。実際、幅 0 では $`\Omega`$ であり、幅 $`m+1`$ では $`(\Omega^{m+1}\cdot\omega+1)\cdot\Omega=\Omega^{m+2}`$ となる。従って 3 か所の引数は $`\Omega^2\cdot2+\Omega,\ \Omega^2\cdot3,\ \Omega^3`$ である。幅の上限は $`\omega`$ なので、層数 0 の根の位置は $`\Omega^\omega`$ である。有限個の引数を使う Veblen 関数の全段階を通過した最小元が SVO である。

</details>

<details>
<summary>同じ接頭辞から積、次の ε 数、ζ 数、Γ 数を作る</summary>

この段落では $`b,c,d,e,f`$ のいずれかを $`a=\psi_0(X)`$ と書く。下の[不動点の証明](#単射性と引数の制約)より、$`a`$ は位置 $`\Omega^a`$ の崩壊候補である。従ってそれより前の ε 数、ζ 数、Γ 数の各区間で、書き込みが $`a`$ 未満なら値も $`a`$ 未満になる。各区間で相異なる値が順序型 $`a`$ だけ取れるので、$`\varepsilon_a=\zeta_a=\Gamma_a=a`$ である。

拡張 Buchholz 側で $`X`$ に $`1`$ を加えると、その次の加法的主順序数 $`a\cdot\omega`$ を得る。$`\Omega,\Omega^2,\Omega^\Omega`$ をそれぞれ元の $`X`$ に加えると、順に $`a`$ より大きい最初の ε 数、ζ 数、Γ 数になる。以下に[標準形の比較](https://github.com/koteitan/trio/blob/main/ebp2bms/proof/ja/psi.md#標準形)からこのことを確かめる。

$`X\lt T\le X+\Omega^\Omega`$ で $`z=\psi_0(T)`$ が標準項とする。$`T=X+R`$ の末尾 $`R`$ を底 $`\Omega`$ の降べき順に書き、最小の指数を $`r`$ とする。ここで $`0\lt\alpha\lt z`$ に対し

```math
z\in\mathrm{ran}(\varphi_\alpha)\quad\Longleftrightarrow\quad r\ge\alpha.
```

この判定の要点は、$`\Omega^\delta\cdot\xi`$ の可算な指数と係数が標準性の条件に入ることである。$`0\lt\delta,\xi\lt\Omega`$ の場合、$`\xi`$ の Cantor 標準形の各 $`\omega^\eta`$ を $`\psi_1(\Omega\cdot\delta+\eta)`$ に替える。$`\Omega\cdot\delta`$ も $`\delta`$ の各 $`\omega^\nu`$ を $`\psi_1(\nu)`$ に替えて表す。従って $`R\lt\Omega^\Omega`$ なら、その指数と係数はすべて $`z`$ 未満になる。実際、そこに現れる可算な部分項は $`G_0(T)\lt T`$ により $`z`$ 未満であり、非零の指数のある場合は $`z`$ が ε 数であることも使える。ε 数の判定は下の $`\delta=0`$ の場合で先に得る。

判定を $`\alpha`$ に関する帰納法で示す。第 0 段は加法的主順序数全体、極限段はそれまでの値域の共通部分である。$`\alpha=\delta+1`$ では、$`z`$ より小さい $`\varphi_\delta`$ の値が順序型 $`z`$ だけあれば、ちょうど $`\varphi_\delta(z)=z`$ となる。

- $`r\gt\delta`$ とする。任意の $`\xi\lt z`$ に対し、$`X`$ と $`\delta,\xi`$ の可算な部分項の引数をすべて抑える $`Z\lt T`$ を取る。具体的には $`X`$ とそれらの引数の最大値を使う。$`0\lt\eta\le\xi`$ に対して $`Z+\Omega^\delta\cdot\eta`$ は $`T`$ 未満で、これを引数にした $`\psi_0`$ は標準項となる。実際、$`\eta`$ の可算な部分項の引数は $`\xi`$ の先頭主項の引数以下で、付け加えた部分の $`\psi_1`$ の引数も $`\Omega^2`$ 未満である。加法で消える末尾を除いても、残る成分の引数はすべて新しい和未満である。このように $`\eta`$ を動かすと帰納法により $`\varphi_\delta`$ の値が得られる。必要なら $`\xi`$ を $`\xi+1`$ にして、任意の $`\xi\lt z`$ 以上の長さを得る。
- $`r=\delta`$ とし、$`T=Q+\Omega^\delta\cdot\xi`$ と最後の次数をまとめる。$`Q`$ より小さい引数の主項は $`z`$ 未満の一つの主項で抑えられる。$`\psi_0(Q)`$ が標準ならそれを使い、そうでなければ $`G_0(Q)`$ のうち $`Q`$ 以上の成分をたどって、引数が $`Q`$ 以上の可算な主項を取る。ここでは $`X`$ の内部の引数は $`X`$ 未満、追加部分の非可算な主項の引数は $`\Omega^2`$ 未満である。残る $`Q`$ 以上 $`T`$ 未満では、帰納法により対象になる引数は $`Q+\Omega^\delta\cdot\eta`$（$`\eta\lt\xi`$）に限られる。$`\xi\lt z`$ かつ $`z`$ は加法的主順序数なので全体の順序型も $`z`$ 未満である。
- $`r\lt\delta`$ なら、既に第 $`\delta`$ 段の値域に入らない。

従って $`r\ge1`$ が ε 数、$`r\ge2`$ が ζ 数の条件である。$`R\lt\Omega^\Omega`$ なら $`r\lt z`$ なので Γ 数には届かない。$`R=\Omega^\Omega`$ では全ての $`\alpha\lt z`$ の値域に入り、初めて Γ 数になる。

BMSOCF 側では、積には前節の $`M_\alpha`$ を使う。$`a`$ は ε 数なので $`1+\omega\cdot a=a`$ である。最初の書き込みが $`a`$ となる区間の先頭は

```math
\Omega\cdot 2+(\Omega\cdot\omega+1)\cdot a=\Omega\cdot a.
```

ここでの候補 $`M_a`$ は $`a`$ の正の倍数である。書き込み $`a`$ を超えるために最初の $`a`$ を飛ばし、$`a\cdot 2,a\cdot 3,\ldots`$ と進む。従って区間内の位置 $`\omega,\omega^\omega`$ でそれぞれ $`a\cdot\omega,a\cdot\omega^\omega`$ を得る。

次に、$`\Omega^2,\Omega^2+\Omega,\Omega^2\cdot 2`$ から始まる区間の候補はそれぞれ ε 数、ζ 数、Γ 数である。どの場合も $`a`$ 未満の候補は順序型 $`a`$ で並ぶ。書き込み $`y\lt a`$ の段階では、候補を 0 から数えて $`2\cdot y+2`$ 番目までに値を取れるので $`a`$ に届かない。一方、ここまでに値は順序型 $`a`$ だけ真に増えているので、それらをすべて超える値は $`a`$ 以上である。次の書き込みは $`a`$ なので $`a`$ 自身を飛ばし、直後の候補を取る。

```math
\begin{aligned}
\widehat\psi(\Omega^2+a)&=\varepsilon_{a+1},\cr
\widehat\psi(\Omega^2+\Omega+a)&=\zeta_{a+1},\cr
\widehat\psi(\Omega^2\cdot 2+a)&=\Gamma_{a+1}.
\end{aligned}
```

</details>

### 単射性と引数の制約

例えば $`c=\psi_0(\Omega_\omega\cdot2)`$ の行で、$`\widehat\psi(t)=c`$ を満たす引数は $`t=\Omega^c`$ だけである。これは下で示す不動点の等式と[単射性](01-def.md#項と比較)から従う。従って、$`b`$ を使って $`\Omega^b+\Omega^b`$ や $`\Omega^{b\cdot2}`$ を作っても $`c`$ は出ない。

**有限の式で届く範囲**　下で扱う $`\widehat\psi(\Omega^\lambda)=\lambda`$ を満たす ε 数 $`\lambda`$（LVO や $`c`$ など）について、$`\lambda`$ 未満の定数と $`\Omega`$ から、加法、乗法、べき乗、$`\widehat\psi`$ を有限回使って得られる可算順序数はすべて $`\lambda`$ 未満である。特に $`\lambda=\mathrm{LVO}`$ とすれば、右端の欄の演算では LVO に届かないことが分かる。例えば $`c`$ の次の ε 数を表せるのは、前の行で得た $`c`$ を追加の定数として使ったためである。

<details>
<summary>有限の式がこの不動点に届かない理由</summary>

下の位置の評価により、全ての引数は $`\Omega^\Omega`$ 未満である。実際、各層の木のランクは $`\lvert Z_2\rvert`$ 以下で、層は可算個しかない。途中で $`\Omega^\Omega`$ 以上になった値は、0 倍、0 乗、底 0 または 1 のべき乗など結果が定数に決まる場合を除き、再びこの範囲に戻らない。

$`\Omega^\Omega`$ 未満で、底 $`\Omega`$ の標準形の指数と係数が全て $`\lambda`$ 未満であるものを考える。$`\lambda`$ は ε 数なので、これは底 $`\omega`$ の Cantor 標準形で各指数が $`\Omega\cdot i+j`$（$`i,j\lt\lambda`$）となることと同値である。

- 加法と乗法では、項の消去、有限係数の演算と指数の加法だけでこの形が保たれる。
- 無限の底 $`u`$ の先頭指数を $`q`$ とすると、非零の極限順序数 $`v`$ に対し $`u^v=\omega^{q\cdot v}`$ である。$`q`$ も上記の形なので、積 $`q\cdot v`$ が $`\Omega^2`$ 未満なら $`\Omega\cdot i+j`$ の形であり、それ以上なら結果は $`\Omega^\Omega`$ 以上となる。有限の底 $`u\ge2`$ では $`v=\omega\cdot d`$ として $`u^v=\omega^d`$ を使う。左から $`\omega`$ で割る操作は Cantor 標準形の有限の指数を 1 減らし、無限の指数を保つ。指数の末尾の有限部分は有限乗法で扱える。
- この形の位置 $`t`$ は $`\Omega^\lambda`$ 未満で、その支持も $`\lambda`$ 未満である。実際、ランク $`r`$ の文字に $`y\ge\lambda`$ が書き込まれたなら、先に並ぶ同じ符号の部分木は合わせて $`\Omega^r\cdot y`$ 以上になる。今の部分木内の移動は $`\Omega^{r+1}`$ 未満なので、次数 $`r`$ の係数は $`y`$ 以上のまま残る。これは係数の条件に反する。よって下で示す $`\widehat\psi(\Omega^\lambda)=\lambda`$ の崩壊条件から $`\widehat\psi(t)\lt\lambda`$ となる。

以上を式の構成に沿って繰り返せばよい。

</details>

一方、表で使う $`F(a)=\widehat\psi(\Omega^{a+\omega})`$ なら、同じ種類の二つの不動点 $`a\lt x`$ の間に値を一つ作れる。実際、$`a+\omega\lt x`$ であり、位置 $`\Omega^a,\Omega^{a+\omega},\Omega^x`$ の支持はすべて空だから、崩壊後も狭義の大小が保たれる。最初の行で $`a=\mathrm{SVO}`$ のときは、左端を $`\Omega^\omega`$ とすればよい。この操作を有限回繰り返しても $`x`$ 未満である。

特に $`a=b,\ x=c`$ の場合、$`\Omega^2\cdot2+b`$ は $`\Omega^{b+\omega}`$ より前にあり、唯一の書き込みは $`b\lt F(b)`$ である。従って崩壊条件から

```math
\Gamma_{b+1}=\widehat\psi(\Omega^2\cdot2+b)
\lt\widehat\psi(\Omega^{b+\omega})\lt c.
```

つまり、$`b`$ の行列に `(1,1,0)(2,1,0)(3,1,0)` を付けた値と、`(1,1,1)` を付けた値との間に、$`b`$ だけを使ってもう一つ値を指定できる。

<details>
<summary>下界に使う不動点と、支持が空になる位置の証明</summary>

$`\lambda=\psi_0(X)`$ を表の可算標準項とする。次のいずれかを満たす行について

```math
\widehat\psi(\Omega^\lambda)=\lambda
```

を示す。

- $`X=\psi_1(\Omega^\Omega)`$（LVO の行）。
- $`X`$ の標準形の最後の主項が $`\psi_v(Y)`$ で $`v\ge 2`$。

以下、拡張 Buchholz の項は[標準形と項の順序](https://github.com/koteitan/trio/blob/main/ebp2bms/proof/ja/psi.md#標準形)で扱う。可算標準項とその値を同一視する。[階数の一致](https://github.com/koteitan/trio/blob/main/ebp2bms/proof/ja/rank.md)により、可算標準項の値より小さい順序数にも標準項がある。

**位置の確認**　図式のランクを [6 節](03-lower.md)の $`\rho_h`$ とし、各層の根のランクは、その層のすべての図式のランクを超える最小の順序数とする。固定した位置からの延長とその位置自身を合わせた部分木の順序型を $`L`$、ランクを $`r`$ とすると

```math
\Omega^r\le L\le\Omega^r\cdot\omega+1\lt\Omega^{r+1}.
```

実際、ランク $`s\lt r`$ の子の部分木を全書き込みについて並べると、帰納法により長さはちょうど $`\Omega^{s+1}`$ である。そのような区間を自然数の符号順に並べ、末尾に親自身を置く。

従って $`0\lt\mu\lt\lvert Z_2\rvert`$ が極限順序数ならば、位置 $`\Omega^\mu`$ の支持は空である。ランクが $`\mu`$ 以上になる最初の層の根で始め、ランクが $`\mu`$ 以上の子があれば、そのうち符号が最小のものを選び、書き込みは空欄にする。ランクが下がるので有限回で止まり、停止点のランクは $`\mu`$ である。それまでに飛ばした層や兄弟の区間は有限個で、各長さは $`\Omega^\mu`$ 未満である。停止点の子の区間は合わせてちょうど $`\Omega^\mu`$ になる。

**下からの評価**　$`\lambda`$ は加法的主順序数で $`\lambda\gt\omega^\omega`$ だから、$`\xi\lt\lambda`$ なら $`\omega\cdot(\xi+1)\lt\lambda`$ である。従って $`\Omega^\lambda`$ より前に、支持が空の位置 $`\Omega^{\omega\cdot(\xi+1)}`$ が順序型 $`\lambda`$ で並ぶ。これらの崩壊値は真に増加し、すべて $`\widehat\psi(\Omega^\lambda)`$ 未満である。

**上からの評価**　位置 $`t\lt\Omega^\lambda`$ を任意に固定する。$`t`$ までの区間で、書き込みを $`\lambda`$ 未満に制限したものを、添字と成分が $`\lambda`$ 未満の有限支持の列に順序を保って写す。比較は最大の相違添字から行う。

具体的には、上の停止点より前で $`t`$ までに必要なのは、それまでに飛ばした部分木と、停止点の子のうち $`t`$ までに現れる有限個の符号の部分木である。同じ符号の各書き込みはまとめて扱う。従ってこれらの根のランクには $`\lambda`$ 未満の共通の上界がある。ランク $`r`$ の親で、子の符号を添字 $`2\cdot r+1`$ に、書き込みを $`2\cdot r`$ に置く。親自身では符号の代わりに $`\omega`$ を置く。空欄は 0、書き込み $`x`$ は $`1+x`$ とする。最上部の区間の番号と書き込みには、これらより上に 2 桁を用意する。さらに全列に共通の最上位桁として、これらの添字より大きく $`\lambda`$ 未満の添字に 1 を置く。これで延長は親より小さく、異なる子は符号、書き込みの順に比較される。

各列 $`u`$ の成分を $`x_i`$ とし、非零の添字を大きい順に足して

```math
B(u)=\sum_{i\text{ の降順},\ x_i\ne 0}
  \psi_1\bigl(\Omega\cdot(i+1)+x_i\bigr)
```

と置く。項の順序により $`u\lt v`$ なら $`B(u)\lt B(v)`$ であり、$`\Omega^2\le B(u)\lt\psi_1(\Omega^2)=\Omega^\Omega`$ である。ここで $`\Omega\cdot(i+1)`$ は $`i+1`$ の Cantor 標準形の各 $`\omega^\eta`$ を $`\psi_1(\eta)`$ に替えて書ける。

次の主張を位置 $`u\le t`$ に関する帰納法で示す。$`c=\psi_0(T)\le\lambda`$ が標準項で、列の添字と成分がすべて $`c`$ 未満、かつ $`T`$ の最後の主項が $`\psi_1(B(u))`$ より大きければ、$`\widehat\psi(u)\lt c`$ である。

実際、各添字、成分、および $`i+1`$ の Cantor 標準形の各指数について、その標準項の成分集合 $`G_0`$ を取る。それらの和集合に 0 を加えた集合の最大元を $`Z`$ とする。どの標準項も $`c`$ 未満なので $`Z\lt T`$ である。次の和を標準形で取る。

```math
T'=Z+\psi_1(B(u)),\qquad c'=\psi_0(T').
```

$`T`$ の最後の主項の条件から $`T'\lt T`$ である。$`T'`$ の内部で添字・成分に由来する引数は $`Z`$ 以下で、ほかの引数は $`B(u)`$ 以下である。実際、各 $`\Omega\cdot(i+1)+x_i`$ は $`\Omega^2`$ 未満なので、項の比較により $`B(u)\lt\psi_1(B(u))`$ である。いずれも $`T'`$ 未満なので $`c'`$ は標準項となる。従って $`c'\lt c`$ で、添字と成分はすべて $`c'`$ 未満である。先行位置 $`v\lt u`$ の書き込みがすべて $`c'`$ 未満なら、共通の最上位桁があるので、その列の添字と成分も $`c'`$ 未満になる。$`B(v)\lt B(u)`$ なので帰納法を $`v,c'`$ に適用でき、$`\widehat\psi(v)\lt c'`$ を得る。よって $`c'`$ は $`u`$ の崩壊条件を満たし、$`\widehat\psi(u)\le c'\lt c`$ である。

$`t`$ の書き込みがすべて $`\lambda`$ 未満なら、この主張を $`u=t,\ c=\lambda`$ に適用できる。従って $`\lambda`$ は $`\Omega^\lambda`$ の崩壊条件を満たす。下からの評価と合わせて等号を得る。

**SRO の場合**　$`n\ge 1`$ で $`S[n]`$ の値を $`\lambda_n=\psi_0(\Omega_{a_n})`$ とする。各 $`\lambda_n`$ は上の第 2 条件を満たす。位置 $`\Omega^{\lambda_n}`$ は支持が空で $`\Omega^{\mathrm{SRO}}`$ に共終なので、[根の極限](01-def.md#根の極限)と同じ議論で $`\widehat\psi(\Omega^{\mathrm{SRO}})=\mathrm{SRO}`$ が従う。

</details>

## SRO を超える例の計算

<details>
<summary>親関係から得る上界と、隣り合う行の間隔</summary>

**上界**　各行列の先祖関係を図式にしたものが表の引数を定める。図式の符号を変えても、幅と初期辺が同じなら証明書の検査結果は変わらない。[6 節](03-lower.md)により、行列の順序型はこの図式のランク以下である。また、書き込みが空欄なら、任意の降下の証明を付けて空欄のまま延長できる。そのたびに崩壊値が下がるので、図式のランクは表の崩壊値以下である。

**下界**　最初の 5 行で、行列を $`M`$、コピー数 $`n+1`$ で 1 回展開した行列を $`P_n`$ とする（$`n\ge 1`$）。$`P_2`$ はどの行でも前の行の行列より大きい。1 行目なら $`P_2`$ は `(0,0,0)(1,1,1)(2,1,1)(3,1,1)` で、SRO の行列より第 4 列で大きい。残りの 4 行では前の行列を真の接頭辞に持つ。[生成行列の比較](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/dc3aa06557e77eb90bf8f961693a00182fc169a3/bms-bounds/CUTS.md)には列の辞書式順序を使える。

$`P_3`$ は $`P_2`$ の後に少なくとも 1 列を付けたもので、追加の先頭列の第 2 成分は正である。その列まで切り詰める。第 3 成分が正なら、コピー数 2 で展開して新しい部分の 1 列目まで切り詰める操作を繰り返す。第 1、第 2 成分は変わらず、第 3 成分が 0 になる。ここで第 2 行を使って展開すると、任意に長く列を追加できる。第 1 成分は引き続き 1 ずつ増える。実際、コピー元は連続する列で、第 1 行では全列がコピー元の先頭を祖先に持ち、加算幅はコピー元の長さになる。

このように第 1 成分が 0 から 1 ずつ増える行列で、接頭辞 $`P`$ を 1 列延ばすと、順序型は少なくとも $`\mathrm{pos}(P)\cdot\omega`$ になる。

実際、末列をコピー数 2 で展開し、新しく増えた部分の先頭 1 列だけを残す操作を繰り返す。各切り詰めはコピー数 1 の展開でできる。新しい末列は、展開に使った行より上では元と同じで、その行では親の値に下がる。第 1 成分が正の間に辞書式に下げていくと、最終的に `(1,0,0)` に達する。実際、第 1 成分を 0 に下げられるのは、残りがともに 0 で、第 1 成分の親が先頭列のときだけである。$`P`$ の第 1 成分は 0 から 1 ずつ増えるので、この直前の値は 1 である。

この `(1,0,0)` をコピー数 $`m`$ で展開すると $`P`$ の $`m`$ 回の連結になる。右端の $`P`$ は先頭の零列から独立に展開できる。それを空にしてから一つ左の $`P`$ を展開できるので、連結の位置は少なくとも $`\mathrm{pos}(P)\cdot m`$ である。任意の有限の $`m`$ が使えるので 1 列当たりの評価が従う。

従って $`P_2`$ に $`k`$ 列を追加すれば位置は少なくとも $`\mathrm{pos}(P_2)\cdot\omega^k`$ である。このような延長が任意の有限の $`k`$ について $`P_3`$ 以下にあるので、

```math
x_{i-1}\cdot\omega^\omega
\le\mathrm{pos}(P_2)\cdot\omega^\omega
\le\mathrm{pos}(P_3)\lt x_i.
```

</details>

<details>
<summary>4 行と 5 行の行列の下界が成り立つ理由</summary>

$`i=2,3`$ とし、$`T=\Pi^1_i\text{-}\mathrm{CA}_0`$、$`p=p_i`$ と置く。$`p`$ 未満の任意の順序数は、$`T`$ で整礎性を証明できる再帰的整列順序のある点より前の順序型になる（[`lt_pto_iff_typein`](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/dc3aa06557e77eb90bf8f961693a00182fc169a3/bms-bounds/Cofinality.lean#L10-L23)）。整列順序の有限和も $`T`$ で扱えるので、$`p`$ は加法的主順序数である。$`\omega^\omega\lt p\lt\lvert Z_2\rvert`$ だから、上の「位置の確認」と「下からの評価」をそのまま使えて、位置 $`\Omega^p`$ の支持は空、$`p\le\widehat\psi(\Omega^p)`$ となる。

逆向きには、位置 $`t\lt\Omega^p`$ で書き込みがすべて $`p`$ 未満のものを固定する。上の「上からの評価」と同じく、$`t`$ までの位置を、最大の相違添字から比較する有限支持の列に写す。使う添字には $`p`$ 未満の共通上界があり、各桁は空欄、自然数、$`\omega`$、または元の書き込みで表せる。書き込み $`x`$ と空欄の区別には $`x`$ より小さい特別な空欄記号を使う。

添字の上界と $`t`$ の書き込みと $`\omega`$ をすべて超える $`\gamma\lt p`$ を選び、上記の整列順序の始切片で表す。次の三つを順につないだ順序に [3 節](01-def.md#3-崩壊関数)の最小値の規則を適用し、その崩壊関数を $`c`$ とする。

1. 順序型 $`\gamma`$ の区間。各位置の支持は空。
2. 添字が $`\gamma`$ 未満、桁が空欄または可算順序数である有限支持の列。支持は空欄以外の桁の値全体。
3. 支持が空の最大元 $`*`$。

ここで $`b=c(*)`$ とすると $`\gamma\le b\lt p`$ である。左の不等式は最初の区間から従う。右の不等式には、[4 節](01-def.md#項と比較)の通りに各桁を部分項で表した有限項の順序を使う。最大元の項を含めれば、抜けがないことからその順序型は $`b`$ を超える。比較は添字の再帰的比較と部分項への再帰でできる。

この項順序の整礎性は $`T`$ で証明できる。[5 節](02-upper.md)の項の議論で、整礎な部分項全体を取るには [`safeSet`](../Internal.lean#L85) の $`\Pi^1_1`$ 内包で足りる。これらを桁とする列の整礎性は添字の整礎性から従う。実際、降下列があれば、各列の最大添字はやがて一定になり、その桁の値もやがて一定になる。そこを除く操作を繰り返せば添字の無限降下を得る。一定になる箇所の選択は算術的内包でできる。そこで [`terms`](../Internal.lean#L152) と同じ最小反例の議論が使える。符号や比較に必要な算術的条件は 5 節と同様に比較式の前提に入れられる。従ってこの項順序の順序型は $`p`$ 未満である。

位置 $`u\le t`$ に対応する列を $`f(u)`$ とする。書き込みがすべて $`b`$ 未満の $`u`$ について、帰納法で

```math
\widehat\psi(u)\le c(f(u))\lt b
```

を得る。右の不等式は最大元の崩壊条件による。左について、$`v\lt u`$ の書き込みがすべて $`c(f(u))`$ 未満なら、追加した定数も $`\gamma`$ 未満で $`\gamma\le c(f(u))`$ だから、$`f(v)`$ の支持もこの値未満である。従って $`\widehat\psi(v)\le c(f(v))\lt c(f(u))`$ であり、$`c(f(u))`$ は $`u`$ の崩壊候補になる。

特に $`\widehat\psi(t)\lt p`$ である。これで $`p`$ 自身が $`\Omega^p`$ の崩壊候補になり、$`\widehat\psi(\Omega^p)=p`$ を得る。

特に $`x_5\lt p_2`$、$`p_2\lt p_3`$ なので、$`x_5+\omega\lt p_2`$、$`p_2+\omega\lt p_3`$ となる。指数がいずれも極限順序数であることから、支持が空の位置を比較すれば $`F(x_5)\lt p_2`$、$`F(p_2)\lt p_3`$ を得る。

</details>
