[← Back](../README.md) | [Chinese (Simplified)](../zh-hans/01-def.md) | [Chinese (Traditional)](../zh-hant/01-def.md) | [English](../en/01-def.md) | [Japanese](../ja/01-def.md) | [Korean](../ko/01-def.md)

# $`\lvert Z_2\rvert`$의 붕괴 함수 정의

[개요](../README-ko.md) | [상계](02-upper.md) | [하계](03-lower.md)

## 1. 유한 반영만으로 만드는 나무

### 도식과 하강

자연수 $`h`$를 고정한다. 도식 $`D`$는 유한열 $`c_0 \lt \cdots \lt c_{w-1}`$와 임의로 표시한 변 $`R_k(c_i,c_j)`$로 이루어진다. $`i \lt j`$이고 $`k \lt h`$ 일 때만 표시할 수 있다. 너비 $`w`$는 0이어도 된다. 상계 $`B`$를 따로 두고 모든 열에 대해 $`c_i \lt B`$를 가정한다.

추론 규칙은 순서와 각 $`R_k`$의 추이성, $`R_k(x,y) \implies x \lt y`$ 및 다음 유한 반영 규칙이다.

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

$`X`$와 $`Y`$는 유한열이며 빈 열과 중복을 허용한다. $`a \le Y_j`$는 두 기호가 같거나 엄격한 부등식이 성립함을 보여 증명한다. 한 번의 복사에서 모든 출력이 동시에 정해지며, 같은 요청의 같은 위치는 같은 기호를 가리킨다. 특히 마지막 줄에서 위쪽 끝점이 $`b`$에서 $`a`$로 옮겨 간다. 한 층 위에서 반영하면 바로 아래층에서 위쪽 끝점으로 가는 변을 보존할 수 있다.

$`E \lt_h D`$라는 것은 $`D`$의 가정으로부터 어떤 $`B' \lt B`$와 그 아래에서 $`E`$의 모든 열 순서와 표시를 실현하는 라벨 열을 유한한 증명으로 얻을 수 있다는 뜻이다. 너비가 줄어들 필요는 없다.

**예** $`a \lt b \lt B`$이고 $`R_0(a,b)`$이면 $`Y=(a)`$를 $`a`$ 아래로 복사할 수 있다. 처음에는 $`X`$를 비워 두고, 그 뒤에는 지금까지 얻은 점을 $`X`$에 넣는다. 이렇게 하면 $`a`$ 아래에 원하는 만큼 많은 점을 순서대로 놓을 수 있다. $`B'=a`$로 두면 너비 2인 도식에서 임의의 유한한 너비를 가진 표시 없는 도식으로 하강할 수 있다. $`R_1(a,b)`$도 성립하면 1층에서 복사하여 $`R_0(Y'_0,a)`$까지 얻는다.

### 부호화 규약

정확한 규칙과 부호는 [CertificateSyntax.lean](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateSyntax.lean)을 표준 자연수에서 해석한 것이다. 도식을 $`(w,e)`$로 나타낸다. $`e`$는 변의 표시를 읽는 괴델의 $`\beta`$ 함수에 쓰는 부호이며 `Forward`를 만족해야 한다. 서로 다른 $`e`$가 같은 변을 나타내더라도 구별한다. 변의 위치는 $`p(k,p(i,j))`$이며 $`p(i,j)=(i+j)^2+i`$이다. 그 위치의 값이 1이면 표시가 있다.

하강은 같은 파일의 $`\operatorname{Accepted}(h,w,e,w',e')`$로 정의한다. **나무의 각 변에는 증명을 붙인다.** 자연수 $`c`$를 $`(n,\mathrm{pf},\mathrm{labels},b)`$와 각 줄의 규칙 번호 및 인수가 담긴 유한한 표로 복호화하고 `Trace`와 `Conclusion`을 검사한다. 복사 요청은 `Smaller`도 만족해야 한다. 이 검사를 $`\operatorname{Check}_h(D,E,c)`$로 쓴다.

- 표와 튜플의 바깥 부호에는 Mathlib의 `Nat.pair`를 오른쪽으로 중첩해 쓴다. 빈 열의 부호는 0이고, 첫 원소가 $`x`$이고 나머지가 $`\mathrm{xs}`$이면 부호는 $`1 + \operatorname{Nat.pair}(x,\operatorname{code}(\mathrm{xs}))`$이다. 증명서 전체는 $`(n,\mathrm{pf},\mathrm{labels},b,\mathrm{rows})`$ 순서로 부호화한다. $`\mathrm{rows}`$는 각 줄의 수열을 부호화한 값들의 열이다. 규칙은 `Rule`의 선언 순서에 따라 0부터 번호를 매기고 수 인수도 선언 순서로 나열한다. 요청은 `Request`의 일곱 성분으로 풀어 쓴다. 길이가 맞지 않는 표는 거부한다.
- 검사는 원시 재귀적이다. $`\beta`$는 모든 입력에 정의되므로 각 줄의 값은 유일하다. `Seen`은 앞선 줄을 탐색한다. 열에 대한 전칭 조건은 주어진 너비만큼 조사하면 된다. 규칙의 인수는 표에서 읽는다. 표준 자연수에서는 $`E \lt_h D \iff \exists c\,\operatorname{Check}_h(D,E,c)`$이다. 정방향은 유한한 각 줄에 증인을 붙이면 된다.
- 표준 자연수에서는 [Checker.lean](../Checker.lean)의 `verify_iff`가 수치 검사 `verify`와 `Check`의 동치성을 보인다. 비표준 모형에서는 [5절](02-upper.md)의 비교식에 조건을 붙여 단어의 각 글자를 읽을 때 필요한 `Accepted`가 성립하는 경우에만 비교를 쓴다.

### 하강의 정초성

각 $`h`$에 대해 임의의 $`Z_2`$ 모형 안에서 공집합이 아닌 모든 도식 집합은 $`\lt_h`$에 관한 극소 원소를 갖는다. 집합과 유한성은 모두 모형 내부에서 해석한다. 다음 두 사실을 사용한다.

1. [CertificateRank.initial](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateRank.lean)은 정렬 순서 $`W`$와 공통 상계를 준다. 그 아래에서 층이 $`h`$ 개인 모든 순방향 도식을 실현할 수 있다. 이때 반영을 한 층 더 쓴다.
2. `transfer`는 $`D`$의 임의의 실현과 검사를 통과한 증명으로부터 같은 $`W`$ 안에서 더 작은 상계를 갖는 $`E`$의 실현을 준다.

주어진 집합에 속한 도식 중 하나라도 실현하는 상계를 모두 모은다. 내포 공리로 이 집합을 만들 수 있다. 가장 작은 상계를 달성하는 도식이 극소 원소다. 최적의 실현을 무한히 여러 번 선택할 필요가 없다. 이 논증을 [Reflection.internalMinimum](../Reflection.lean)에서 형식화했다.

## 2. 붕괴 전의 순서

### 유한 반영의 증명서가 붙은 단어

$`\mathcal D_h`$를 1절에서 정의한 $`h`$ 층 도식들의 집합이라 하자. 도식과 증명서를 글자로 바꾸기 위해 Mathlib의 `Nat.pair`를 $`\pi`$로 쓴다. 이는 1절에서 변의 위치를 정한 $`p`$와 다른 함수다.

```math
\pi(i,j)=
\begin{cases}
j^2+i & (i \lt j), \cr
i^2+i+j & (j \le i),
\end{cases}
\qquad
\operatorname{code}((w,e))=\pi(w,e).
```

정렬 순서 $`X`$에 모든 원소보다 작은 빈칸 $`\bot`$를 추가한 것을 $`X_\bot`$라 한다. 글자 하나는 $`(d,x)\in\mathbb N\times X_\bot`$이다. $`d`$는 도식과 증명서의 부호이고 $`x`$는 자유롭게 적을 수 있는 값이다.

$`T_h(X)`$는 빈 단어 $`\varepsilon`$와 다음 조건을 만족하는 길이 $`\ell\ge 1`$의 단어 $`u=\langle(d_i,x_i)\rangle_{i\lt\ell}`$로 이루어진다. 도식의 열 $`D_0,\ldots,D_{\ell-1}\in\mathcal D_h`$와 증명서의 열 $`c_1,\ldots,c_{\ell-1}\in\mathbb N`$가 존재하여 다음을 만족해야 한다.

```math
\begin{aligned}
d_0 &= \operatorname{code}(D_0), \cr
d_i &= \pi(\operatorname{code}(D_i),c_i)
    && (1 \le i \lt \ell), \cr
&\operatorname{Check}_h(D_{i-1},D_i,c_i)
    && (1 \le i \lt \ell).
\end{aligned}
```

첫 글자는 출발점을 지정하고 이후의 각 글자는 유한 반영에 의한 하강을 한 번씩 증명한다. 적어 둔 값 $`x_i`$는 증명 검사에 영향을 주지 않는다.

### 단어와 뿌리의 순서

글자는 먼저 $`d`$를 비교하고 같으면 $`x`$를 비교하는 사전식 순서로 배열한다. 단어에는 Kleene–Brouwer 순서를 준다. $`a::u`$는 글자 $`a`$를 단어 $`u`$의 맨 앞에 붙인 것이다.

```math
\begin{aligned}
a::u &\lt_{\mathrm{KB}} \varepsilon, \cr
a::u \lt_{\mathrm{KB}} b::v
&\iff a \lt_{\mathrm{lex}} b
 \lor (a=b \land u \lt_{\mathrm{KB}} v).
\end{aligned}
```

빈 단어가 가장 크다. 단어를 진정으로 연장하면 순서가 내려간다. 공집합이 아닌 단어 집합에서 최소 원소를 찾기 위해, 빈 단어 이외의 단어가 있으면 가장 작은 첫 글자를 고르고 그 글자로 시작하는 단어의 나머지에 같은 논증을 적용한다. 첫 도식이 정해진 뒤에는 도식이 엄격히 하강하므로 1절의 정초 귀납법을 쓸 수 있다. 빈 단어만 있으면 그것이 최소 원소다.

각 $`T_h(X)`$를 $`h`$가 증가하는 순서로 이어 붙이고 마지막에 최대 원소 $`J_\omega`$를 추가한다.

```math
\begin{aligned}
F(X) &= \left(\sum_{h\lt\omega} T_h(X)\right)+\{J_\omega\},
& J_h &= (h,\varepsilon), \cr
(i,u)\lt_F(j,v) &\iff i\lt j\lor(i=j\land u\lt_{\mathrm{KB}}v),
& (i,u)&\lt_F J_\omega .
\end{aligned}
```

## 3. 붕괴 함수

$`\Omega=\omega_1`$을 최초의 비가산 순서수라 하자. 붕괴 함수 $`\psi_{\mathrm{FR}}\colon F(\Omega)\to\Omega`$의 인수는 층수와 단어의 쌍 $`(h,u)`$ 또는 최대 원소 $`J_\omega`$이다. 이하 $`\psi=\psi_{\mathrm{FR}}`$로 줄여 쓴다.

### 적어 둔 값이 정하는 하한

인수 $`t`$의 **지지집합** $`K(t)`$는 빈칸을 제외하고 적어 둔 값들의 집합이다. 도식과 증명서의 부호는 포함하지 않는다.

```math
\begin{aligned}
K\bigl(h,\langle(d_i,x_i)\rangle_{i\lt\ell}\bigr)
  &= \{x_i\mid i\lt\ell,\ x_i\ne\bot\}, \cr
K(J_h)&=K(J_\omega)=\varnothing, \cr
\operatorname{need}(t)&=\sup\{\xi+1\mid \xi\in K(t)\}.
\end{aligned}
```

공집합의 상한은 0으로 정한다. 예를 들어 적어 둔 값이 $`\bot,3,\omega`$이면 하한은 $`\omega+1`$이다. $`K(t)\lt b`$는 모든 값이 $`b`$보다 작다는 뜻이며 $`\operatorname{need}(t)\le b`$와 동치다.

### 유한 반영 나무를 따른 재귀

$`b\lt\Omega`$ 일 때 $`T_i(b)`$에서는 빈칸이나 $`b`$ 미만의 순서수만 적을 수 있다. 인수 $`t`$보다 앞서는 단어 중 이 제약을 만족하는 것들의 집합을 $`S_t(b)`$라 한다.

```math
\begin{aligned}
S_{(h,u)}(b)
  &= \{(i,v)\mid i\lt h,\ v\in T_i(b)\} \cr
  &\quad{}\cup\{(h,v)\mid v\in T_h(b),\ v\lt_{\mathrm{KB}}u\}, \cr
S_{J_\omega}(b)
  &= \{(i,v)\mid i\lt\omega,\ v\in T_i(b)\}.
\end{aligned}
```

**정의** $`F(\Omega)`$의 순서에 따라 $`\psi_{\mathrm{FR}}(t)`$를 다음과 같이 재귀적으로 정의한다.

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

$`t`$에 적힌 모든 값과, $`b`$ 미만의 값만으로 쓸 수 있는 모든 선행 단어의 붕괴값을 동시에 초과하는 가장 작은 $`b`$를 택한다. 우변은 $`s\lt_F t`$인 경우의 값만 참조한다. [FiniteReflection.lean](../FiniteReflection.lean)의 `FR.psiFR`은 [Collapse.lean](../Collapse.lean)의 `Collapse.Data.psi`에 위의 $`F(\Omega)`$와 $`\operatorname{need}`$를 적용한 것이다.

특히 $`J_\omega`$의 지지집합은 비어 있으며 모든 유한 층수의 단어가 대상이다. 주정리에 쓰이는 값은 다음과 같다.

```math
\psi_{\mathrm{FR}}(J_\omega)
=\min\left\{b\lt\Omega \;\middle|\;
\forall h\lt\omega\ \forall u\in T_h(b)\;
\psi_{\mathrm{FR}}(h,u)\lt b
\right\}.
```

순서수 자체를 인수로 쓸 수도 있다. $`t`$ 앞부분의 순서형을 $`\alpha_t`$라 하면 같은 함수를 다음처럼 나타낼 수 있다.

```math
\begin{aligned}
\alpha_t &= \operatorname{otp}\bigl(\{s\in F(\Omega)\mid s\lt_F t\},\lt_F\bigr), \cr
\widehat\psi_{\mathrm{FR}} &\colon \operatorname{otp}(F(\Omega))\to\Omega,
&\widehat\psi_{\mathrm{FR}}(\alpha_t)&=\psi_{\mathrm{FR}}(t).
\end{aligned}
```

첫 글자에 임의의 가산 순서수를 적을 수 있으므로 이미 $`\alpha_{J_0}\ge\Omega`$이다. 한편 붕괴값은 다음과 같이 항상 가산이다.

### 최솟값의 존재

$`t`$를 고정하고 앞선 단어들의 붕괴값이 정해졌다고 하자. 다음 반복으로도 정의에 나오는 최솟값을 얻을 수 있다.

```math
\begin{aligned}
b_0 &= \operatorname{need}(t), \cr
b_{n+1} &= \sup\{\psi(s)+1\mid s\in S_t(b_n)\}, \cr
\psi(t) &= \sup_{n\lt\omega} b_n.
\end{aligned}
```

가산인 $`b`$에 대해 $`S_t(b)`$는 가산이다. 자연수와 $`b`$ 미만의 순서수와 빈칸으로 이루어진 유한 단어만 쓰기 때문이다. 따라서 각 단계와 그 상한 $`B=\sup_{n\lt\omega}b_n`$는 가산이다.

$`s\in S_t(B)`$라 하자. 지지집합이 유한하므로 $`\operatorname{need}(s)`$는 0이거나 후속 순서수다. 따라서 $`\operatorname{need}(s)\le B`$이면 어떤 $`n`$에 대해 $`\operatorname{need}(s)\le b_n`$이다. 이때 $`\psi(s)\lt b_{n+1}\le B`$이므로 $`B`$는 정의의 조건을 만족한다. 반대로 조건을 만족하는 임의의 $`b`$에 대해 귀납법으로 $`b_n\le b`$을 얻는다. 따라서 $`B`$가 최솟값이다.

### 뿌리의 극한

뿌리의 지지집합은 비어 있으므로 $`\psi(J_h)\lt\psi(J_{h+1})\lt\psi(J_\omega)`$이다. 반대로 $`b=\sup_{h\lt\omega}\psi(J_h)`$라 하자. $`s\in S_{J_\omega}(b)`$이면 충분히 큰 $`h`$에 대해 $`s\lt_F J_h`$와 $`K(s)\lt\psi(J_h)`$가 동시에 성립한다. 따라서 $`\psi(s)\lt\psi(J_h)\lt b`$이다. $`b`$는 마지막 점의 후보이므로 $`\psi(J_\omega)=b`$을 얻는다.

## 4. 유한 항에 의한 표기

### 작은 값의 예

$`h`$가 0일 때 처음 두 데이터 0과 1은 각각 $`\operatorname{Nat.pair}(0,0)`$과 $`\operatorname{Nat.pair}(0,1)`$로, 둘 다 너비가 0인 도식이다. 증명을 시작할 가정이 없어 $`B' \lt B`$를 얻을 수 없으므로 어느 단어도 연장할 수 없다. 층수를 생략하고 데이터 $`d`$와 적어 둔 값 $`x`$를 가진 한 글자 단어를 $`[d,x]`$로 쓴다.

```math
\begin{aligned}
\psi([0,\bot]) &= 0, \cr
\psi([0,x]) &= x+1 \qquad (x \lt \Omega), \cr
\psi([1,\bot]) &= \omega.
\end{aligned}
```

두 번째 줄에서 $`x`$ 미만의 각 $`y`$에 대한 값이 이미 $`y+1`$라면 $`x+1`$이 가장 작은 후보다. 세 번째 줄을 3절의 반복으로 확인하자. $`t=[1,\bot]`$로 두면 $`t`$보다 앞서는 단어는 데이터가 0인 것뿐이다. 빈칸은 $`b=0`$ 일 때도 쓸 수 있다.

```math
\begin{aligned}
S_t(b) &= \{[0,\bot]\}\cup\{[0,x]\mid x\lt b\}, \cr
b_0 &= 0, \cr
b_{n+1} &= \sup\bigl(\{1\}\cup\{x+2\mid x\lt b_n\}\bigr).
\end{aligned}
```

따라서 $`b_n=n`$이고 $`\psi([1,\bot])=\sup_{n\lt\omega}n=\omega`$을 얻는다.

### 항과 비교

항을 $`P(u)`$로 쓴다. $`u`$는 층수 $`h`$와 적법한 단어의 쌍이다. 각 글자에는 빈칸이나 이미 만든 항을 적을 수 있다. 빈 단어도 허용한다. 마지막 점 $`J_\omega`$는 항에 넣지 않는다. 이하 $`h`$를 고정한 단편 $`\mathrm{OT}_h`$에서는 **중첩된 항 안에서도** 층수를 0부터 $`h`$까지로 제한한다.

항의 값은 적혀 있는 항들을 그 값으로 바꾼 인수에 $`\psi`$를 적용한 것이다. 비교할 때는 순서수를 계산할 필요가 없다. $`\operatorname{sub}(u)`$는 $`u`$의 각 글자에 직접 적힌 항들의 집합이다.

```math
\begin{aligned}
P(u) \lt P(v) \iff {}&
\bigl(u \lt_F v \land \forall a \in \operatorname{sub}(u)\, (a \lt P(v))\bigr) \cr
&{}\lor \bigl(\exists b \in \operatorname{sub}(v)\, (P(u)=b \lor P(u) \lt b)\bigr).
\end{aligned}
```

$`\lt_F`$는 2절의 비교이고 적힌 값끼리 비교할 때 이 규칙을 재귀적으로 쓴다. 등호는 구문적 일치로 판정한다. 모든 재귀 호출에서 두 항의 크기의 합이 줄어든다.

**정확성** 의미론적 인수 $`s`$와 $`t`$에 대해 첫째 조건이면 닫힘 조건에서 $`\psi(s) \lt \psi(t)`$가 따른다. 둘째 조건에서도 적힌 값은 $`\psi(t)`$보다 작다. 반대로 $`\psi(s) \lt \psi(t)`$라고 하자. $`s \lt t`$이면 $`K(s) \lt \psi(s) \lt \psi(t)`$이다. $`t \lt s`$ 일 때 $`K(t) \lt \psi(s)`$이면 닫힘 조건에 모순되므로 둘째 조건이 성립한다. 또한 $`s \lt t`$ 일 때 두 값이 같아도 닫힘 조건에 모순된다. 따라서 $`\psi`$는 단사다. 두 항의 크기의 합에 대한 귀납법으로 비교와 등호 판정의 정확성을 함께 얻는다.

**빈틈이 없음** $`a \lt \psi(J_h)`$라고 하자. 다음 조건을 생각한다.

```math
s \le J_h,\qquad K(s) \lt a,\qquad a \le \psi(s)
```

위 조건을 만족하는 첫 $`s`$를 고른다. 뿌리 자체가 후보이므로 존재한다. $`s`$의 최소성에 의해 $`a`$는 $`s`$의 붕괴 조건을 만족한다. 따라서 $`\psi(s) = a`$이고 $`s \lt J_h`$이다. 지지집합의 각 값은 $`a`$ 미만이므로 $`a`$에 대한 귀납법으로 이들을 항으로 바꿀 수 있다.

**단편의 위쪽 경계** $`P(J_h)`$ 자체를 글자에 적으면 그 값은 $`\psi(J_h)`$을 넘는다. 따라서 $`\mathrm{OT}_h`$ 전체에 대해서는 다음 부등식을 쓴다.

```math
\psi(J_h) \lt \operatorname{otp}(\mathrm{OT}_h) \le \psi(J_{h+1}).
```

왼쪽 부등식은 빈틈이 없다는 사실과 뿌리 자체를 나타내는 항에서 나온다. 오른쪽은 모든 인수가 $`J_{h+1}`$보다 작으므로 항에 대한 구조적 귀납법으로 얻는다. 정확히 $`\psi(J_h)`$ 미만의 시작 구간을 얻으려면 어떤 위치에도 $`J_h`$를 허용하지 않고 모든 인수를 $`J_h`$ 미만으로 제한하면 된다.

## Lean 형식화

| 파일 | Lean으로 검증한 내용 |
| --- | --- |
| [Collapse.lean](../Collapse.lean) | 유한 지지집합의 상계와 가산성 조건을 갖는 일반 정렬 순서에서의 $`\psi`$의 정의, 닫힘과 최소성, 비교식, 단사성, 빈틈이 없음, 뿌리의 극한, 단어의 극소 원소 `kb_min`, 항의 정초성을 위한 귀납법 `terms_wf` |
| [FiniteReflection.lean](../FiniteReflection.lean) | 증명서와 하강의 대응 `step_iff`, 구체적인 $`F(\Omega)`$의 정초성 `head_wf`, 붕괴 함수 `psiFR`, 뿌리의 극한 `limit`, [6절](03-lower.md)의 하계 `FR.lower` |
| [Terms.lean](../Terms.lean) | 유한 항 $`\mathrm{OT}_h`$와 값의 유일성, 4절의 순서형 상계와 하계 `root_lt_type` 및 `type_le_next`, 모든 단편의 상한 `sup_types`, 단편의 매장으로 상계를 얻는 `upper_of_covered` |
| [Compare.lean](../Compare.lean) | 유한 항 비교 함수 `before`와 적법한 항에서 비교 결과가 순서수의 대소와 일치한다는 `before_iff` |

## 관련 구성

- [bms-wo-sigma-1의 Por.reflect](https://github.com/koteitan/bms-wo-sigma-1/blob/a5fd68e4825e7134bd5624f930d8243574a73b79/Por/Reflection.lean)는 내부의 변과 낮은 층의 위쪽 끝점에 관한 술어를 하나의 유한 도식으로 반영한다. 1절에서는 이 중 긍정적인 정보를 사용했다. $`Y`$에 중복이 있으면 서로 다른 점들을 오름차순으로 반영한 후 원래 첨자로 되돌리면 된다. 고정된 $`h`$에서의 증명 가능성에는 `z2_eq_bm4`의 유한 층 해석을 썼다. 두 관계의 외연이 같다고 가정하지 않는다.
- 붕괴 조건은 [Freund, Π¹₁-Comprehension as a Well-Ordering Principle, 정의 1.2와 명제 2.6](https://arxiv.org/pdf/1809.06759)의 Bachmann–Howard 유형이다. 여기서는 유한 반영의 증명서를 갖는 하강열을 입력으로 삼고 글자에 적힌 값 중 빈칸을 제외한 것들로 지지집합을 구성한다.
- 유한 단계를 외부에서 고정하고 그 상한을 취하는 방식은 [아라이 논문의 정리 1.4](https://arxiv.org/pdf/2311.12459#page=2)와 [oa-of-pi-n-collection-lean의 대응표](https://github.com/koteitan/oa-of-pi-n-collection-lean/blob/04b889b95cc7d6f319b3175add67936b1acb0b2e/notes/00-paper-map.md)를 참고했다. 해당 논문은 $`Z_2`$에 종속 선택 공리를 포함한다. 여기서는 이론을 [Item1SchemaChallenge.Z2](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/SchemaChallenge.lean)로 고정한다. $`J_h`$와 아라이의 $`I_N`$ 사이의 대응이나 두 $`\psi`$ 함수의 단계별 일치를 주장하지 않는다.

---

[개요](../README-ko.md) | [상계](02-upper.md) | [하계](03-lower.md)
