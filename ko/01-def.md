[← Back](../README.md) | [Chinese (Simplified)](../zh-hans/01-def.md) | [Chinese (Traditional)](../zh-hant/01-def.md) | [English](../en/01-def.md) | [Japanese](../ja/01-def.md) | [Korean](../ko/01-def.md)

# $`\lvert Z_2\rvert`$의 붕괴 함수 정의

[개요](../README-ko.md) | [상계](02-upper.md) | [하계](03-lower.md)

## 1. 유한 반영만으로 만드는 나무

### 도식과 초기 가정

**도식의 점과 너비**　층수 $`h`$를 고정한다. 두 수 $`h,w`$는 모두 음이 아닌 정수이다. 왼쪽부터 차례로 나열한 서로 다른 기호 $`w`$개를 $`c_0,\ldots,c_{w-1}`$이라 하고, 이들을 도식 $`D`$의 **점**이라 부른다. 점들의 집합을 $`V_D`$로 쓰고 그 원소 수를 도식의 **너비**로 정의한다.

```math
V_D=\{c_i\mid 0\le i\lt w\},\qquad
\mathrm{width}(D)=\lvert V_D\rvert=w.
```

너비가 0이면 $`V_D=\varnothing`$이다. 상계를 나타내는 기호 $`B`$와 나중에 유한 반영으로 만드는 복사본은 $`V_D`$에 포함하지 않는다.

**초기 변**　각 층 $`k\lt h`$에서 왼쪽에서 오른쪽으로 향하는 점의 쌍을 임의로 고른다. 그 첨자 쌍의 집합을 $`A_k(D)`$라 한다.

```math
A_k(D) \subseteq \{(i,j)\in\mathbb N^2 \mid i \lt j \lt w\}.
```

$`(i,j)\in A_k(D)`$이면 점 $`c_i`$에서 점 $`c_j`$로 층 $`k`$의 **초기 변**을 긋는다. 이 집합은 비어 있어도 된다.

$`x \mathrel{◁}_k y`$는 층 $`k`$에서 $`x`$로부터 $`y`$로 향하는 변이 있다는 명제이다. 이 명제는 초기 변으로 가정할 수도 있고 아래 추론 규칙으로 도출할 수도 있다.

다음 세 규칙으로 도식에서 초기 가정을 읽어 낸다. **가로선 위에는 전제, 아래에는 결론을 쓴다.**

```math
\frac{i \lt j \lt w}{c_i \lt c_j}
\qquad
\frac{i \lt w}{c_i \lt B}
\qquad
\frac{(i,j)\in A_k(D)}{c_i \mathrel{◁}_k c_j}
```

**예**　층이 하나이고 너비가 3인 도식에서 $`A_0(D)=\{(0,1),(1,2)\}`$라 하자. 초기 변은 $`c_0 \mathrel{◁}_0 c_1`$과 $`c_1 \mathrel{◁}_0 c_2`$ 두 개이다. 아래의 추이율로 $`c_0 \mathrel{◁}_0 c_2`$를 도출해도 여전히 $`(0,2)\notin A_0(D)`$이다.

### 추론 규칙

세 종류의 초기 가정에서 다음 규칙으로 새 명제를 도출한다.

#### 1. 추이율

```math
\frac{x \lt y \qquad y \lt z}{x \lt z}
\qquad
\frac{x \mathrel{◁}_k y \qquad y \mathrel{◁}_k z}{x \mathrel{◁}_k z}
```

#### 2. 변에서 순서를 얻는 규칙

```math
\frac{x \mathrel{◁}_k y}{x \lt y}
```

#### 3. 유한 반영

유한열 $`X=(X_i)_{i\lt p}`$를 고정한 채 유한열 $`Y=(Y_j)_{j\lt q}`$ 전체를 $`a`$ 아래로 한꺼번에 복사한다. 두 열 모두 빈 열일 수 있고 같은 성분이 반복되어도 된다.

**공통 전제**　층 $`n \lt h`$에서 다음 조건이 모두 성립함을 $`P=P_n(a,b;X,Y)`$로 쓴다.

```math
\frac{a \mathrel{◁}_n b \qquad
      (X_i \lt a)_{i\lt p} \qquad
      (a \le Y_j \lt b)_{j\lt q}}
     {P_n(a,b;X,Y)}
```

첨자 범위 안의 모든 성분에 대해 전제를 보인다. $`a \le Y_j`$는 두 기호가 같음을 확인하거나 $`a \lt Y_j`$를 도출하여 보인다.

**복사본의 위치**　$`P`$에 대해 $`Y`$와 길이가 같은 복사본 $`Y'`$를 하나 만든다. **아래의 모든 규칙에서 같은 $`P`$에는 같은 $`Y'`$를 쓴다.**

```math
\frac{P}{Y'_j \lt a}
\qquad
\frac{P}{X_i \lt Y'_j}
```

**$`X`$에서 출발하는 변의 보존**

```math
\frac{P \qquad X_i \mathrel{◁}_k Y_j}
     {X_i \mathrel{◁}_k Y'_j}
```

**$`Y`$ 내부의 순서와 변의 보존**

```math
\frac{P \qquad Y_i \lt Y_j}
     {Y'_i \lt Y'_j}
\qquad
\frac{P \qquad Y_i \mathrel{◁}_k Y_j}
     {Y'_i \mathrel{◁}_k Y'_j}
```

**상단으로 향하는 변의 보존**　위 규칙에서 $`k`$는 임의의 층이다. 상단을 $`b`$에서 $`a`$로 옮기는 다음 규칙만 $`n`$보다 낮은 층에 한정한다.

```math
\frac{P \qquad Y_j \mathrel{◁}_m b \qquad m \lt n}
     {Y'_j \mathrel{◁}_m a}
```

**예**　$`a \mathrel{◁}_1 b`$과 $`a \mathrel{◁}_0 b`$을 가정하고 $`n=1`$, $`X=()`$, $`Y=(a)`$로 둔다. 규칙 2에서 $`a \lt b`$를 얻으므로 $`P=P_1(a,b;(),(a))`$가 성립한다. $`Y_0=a`$이므로 다음 두 결론은 같은 점 $`Y'_0`$에 대해 성립한다.

```math
\frac{P}{Y'_0 \lt a}
\qquad
\frac{P \qquad a \mathrel{◁}_0 b \qquad 0 \lt 1}
     {Y'_0 \mathrel{◁}_0 a}
```

### 도식의 하강

도식 $`D`$의 초기 가정에서 시작하는 유한한 증명을 $`\Gamma=(\varphi_0,\ldots,\varphi_{N-1})`$라 하자. 각 줄에서는 초기 가정을 읽어 내거나 앞선 줄들을 전제로 추론한다. $`\Gamma\vdash\varphi`$는 이 증명에 $`\varphi`$가 나타난다는 뜻이다.

```math
\Gamma\vdash\varphi
\iff \exists t\lt N\ (\varphi_t=\varphi).
```

**하강 전후의 너비**　층수가 $`h`$로 같은 두 도식을 $`D=(w,e)`$, $`E=(v,f)`$로 쓴다. 첫째 성분은 너비이고 둘째 성분은 [초기 변의 부호](#도식과-증명의-부호)이다.

```math
\mathrm{width}(D)=\lvert V_D\rvert=w,\qquad \mathrm{width}(E)=\lvert V_E\rvert=v.
```

$`E`$의 점을 왼쪽부터 차례로 $`c'_0,\ldots,c'_{v-1}`$이라 하고 각 점 $`c'_i`$에 라벨 $`z_i`$를 붙인다. $`v=0`$이면 라벨의 열은 빈 열이다.

**하강 조건**　$`D`$의 상계 $`B`$보다 엄밀히 작은 상계 $`B'`$ 아래에 $`E`$의 각 점을 순서와 초기 변을 보존하며 놓을 수 있을 때 $`E\lt_h D`$로 쓴다. 즉, 다음 조건을 모두 만족하는 하나의 증명 $`\Gamma`$와 라벨 $`B',z_0,\ldots,z_{v-1}`$이 존재해야 한다.

```math
\begin{aligned}
&\Gamma\vdash B'\lt B, \cr
&\Gamma\vdash z_i\lt B' && (i\lt v), \cr
&\Gamma\vdash z_i\lt z_j && (i\lt j\lt v), \cr
&\Gamma\vdash z_i\mathrel{◁}_k z_j
  && (k\lt h,\ (i,j)\in A_k(E)).
\end{aligned}
```

너비가 줄어들 필요는 없다. 예를 들어 $`a\lt b\lt B`$와 $`a\mathrel{◁}_0 b`$을 초기 가정으로 삼고 $`Y=(a)`$로 둔다. 처음에 $`X`$는 빈 열로 두고, 복사할 때마다 그때까지 복사로 얻은 점을 모두 $`X`$에 넣는다. 임의의 $`v\ge 1`$에 대해 다음을 도출할 수 있다.

```math
z_0\lt\cdots\lt z_{v-1}\lt a\lt B
```

$`v=0`$이면 $`a\lt B`$만으로 충분하다. $`B'=a`$로 두면 너비가 2인 도식에서 초기 변이 없고 너비가 임의의 유한한 값인 도식으로 하강할 수 있다.

### 도식과 증명의 부호

다음 절에서 단어를 비교하기 위해 도식과 증명에 부여할 자연수 부호를 정한다. 전단사 $`\pi\colon\mathbb N^2\to\mathbb N`$와 단사 $`p\colon\mathbb N^2\to\mathbb N`$을 다음과 같이 정의한다.

```math
\pi(i,j)=
\begin{cases}
j^2+i & (i \lt j), \cr
i^2+i+j & (j \le i),
\end{cases}
\qquad
p(i,j)=(i+j)^2+i.
```

$`\pi`$는 도식이나 증명을 하나의 수로 묶을 때 쓰고, $`p`$는 증명 안에서 쓴다. 유한열의 성분은 Gödel의 $`\beta`$ 함수로 읽어 낸다.

```math
\beta(\pi(u,v),t)=u\bmod\bigl(1+(t+1)v\bigr).
```

도식 $`D=(w,e)`$의 너비를 $`w`$, 초기 변의 부호를 $`e`$라 한다. $`k\lt h`$에 대해 다음과 같이 정의한다.

```math
\begin{aligned}
A_k(D)&=\{(i,j)\mid i,j\lt w,\ \beta(e,p(k,p(i,j)))=1\}, \cr
\mathcal D_h
&=\{D=(w,e)\in\mathbb N^2\mid
  \forall k\lt h\ \forall(i,j)\in A_k(D)\ (i\lt j)\}, \cr
\mathrm{code}(D)&=\pi(w,e).
\end{aligned}
```

Gödel의 $`\beta`$ 함수로 모든 유한열을 부호화할 수 있다. 따라서 초기 변을 어떻게 선택해도 그 선택을 나타내는 $`e`$가 존재한다. 모든 층의 초기 변이 같아도 부호 $`e`$가 다르면 서로 다른 도식으로 본다.

**나무의 각 변에 하강의 증명을 붙인다.** $`D`$에서 $`E`$로의 하강을 보이는 증명과 라벨의 부호 전체를 $`\mathcal C_h(D,E)`$라 한다. 부호화 방법은 [부록](#하강-증명의-부호화)에서 정한다.

```math
E\lt_h D \iff \mathcal C_h(D,E)\ne\varnothing.
```

### 정초성의 근거

고정된 $`h`$에 대해 Goucher의 유한 도식 반영에서 얻는 다음 두 결과를 쓴다. 도식 $`D`$을 정렬 순서 $`(W,\lt_W)`$에 배치할 때 열의 순서와 각 층의 초기 변을 보존하며 배치할 수 있는 상계들의 집합을 $`U(D)`$라 한다. $`W`$ 위에서 층 $`k`$의 관계를 $`\mathrel{◁}^{W}_k`$로 쓰면 다음과 같다.

```math
b\in U(D) \iff b\in W\ \land
\exists(z_i)_{i\lt w}\in W^w
\begin{cases}
z_i\lt_W b & (i\lt w),\cr
z_i\lt_W z_j & (i\lt j\lt w),\cr
z_i\mathrel{◁}^{W}_k z_j & (k\lt h,\ (i,j)\in A_k(D)).
\end{cases}
```

다음 두 조건을 동시에 만족하는 $`W`$와 각 층의 관계가 존재한다.

```math
\begin{aligned}
&\exists b_0\in W\ \forall D\in\mathcal D_h\ (b_0\in U(D)), \cr
&E\lt_h D\ \land\ b\in U(D)
  \implies \exists b'\lt_W b\ (b'\in U(E)).
\end{aligned}
```

첫째 식은 모든 도식에 공통인 상계를 준다. 둘째 식은 도식이 하강할 때 그 도식을 실현하는 데 쓰는 상계도 낮출 수 있음을 보인다.

공집합이 아닌 $`S\subseteq\mathcal D_h`$에 대해 다음과 같이 둔다.

```math
b_*=\min_{\lt_W}\{b\in W\mid \exists D\in S\ (b\in U(D))\}
```

$`b_*\in U(D)`$을 만족하는 $`D\in S`$를 택하자. $`E\in S`$이고 $`E\lt_h D`$이면 둘째 식이 $`b_*`$의 최소성에 모순된다. 따라서 $`D`$는 $`S`$의 극소 원소이다. 이 논증은 [5절](02-upper.md)에서 쓰는 $`Z_2`$의 각 모형 안에서도 성립한다.

## 2. 붕괴 전의 순서

### 유한 반영의 증명서가 붙은 단어

정렬 순서 $`X`$에 모든 원소보다 작은 빈칸 $`\bot`$를 추가한 것을 $`X_\bot`$라 한다. 글자 하나는 $`(d,x)\in\mathbb N\times X_\bot`$이다. $`d`$는 도식과 증명서의 부호이고 $`x`$는 자유롭게 적을 수 있는 값이다.

$`T_h(X)`$는 빈 단어 $`\varepsilon`$와 다음 조건을 만족하는 길이 $`\ell\ge 1`$의 단어 $`u=\langle(d_i,x_i)\rangle_{i\lt\ell}`$로 이루어진다. 도식의 열 $`D_0,\ldots,D_{\ell-1}\in\mathcal D_h`$와 증명서의 열 $`c_1,\ldots,c_{\ell-1}\in\mathbb N`$가 존재하여 다음을 만족해야 한다.

```math
\begin{aligned}
d_0 &= \mathrm{code}(D_0), \cr
d_i &= \pi(\mathrm{code}(D_i),c_i)
    && (1 \le i \lt \ell), \cr
&c_i\in\mathcal C_h(D_{i-1},D_i)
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
\mathrm{need}(t)&=\sup\{\xi+1\mid \xi\in K(t)\}.
\end{aligned}
```

공집합의 상한은 0으로 정한다. 예를 들어 적어 둔 값이 $`\bot,3,\omega`$이면 하한은 $`\omega+1`$이다. $`K(t)\lt b`$는 모든 값이 $`b`$보다 작다는 뜻이며 $`\mathrm{need}(t)\le b`$와 동치다.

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
&\mathrm{need}(t)\le b \cr
&{}\land \forall s\in S_t(b)\;\bigl(\psi_{\mathrm{FR}}(s)\lt b\bigr)
\end{aligned}
\right\}
}
```

$`t`$에 적힌 모든 값과, $`b`$ 미만의 값만으로 쓸 수 있는 모든 선행 단어의 붕괴값을 동시에 초과하는 가장 작은 $`b`$를 택한다. 우변은 $`s\lt_F t`$인 경우의 값만 참조한다.

특히 $`J_\omega`$에서는 지지집합이 비어 있고 모든 유한 층수의 단어를 고려한다. 이 점에서의 붕괴값은 다음과 같다.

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
\alpha_t &= \mathrm{otp}\bigl(\{s\in F(\Omega)\mid s\lt_F t\},\lt_F\bigr), \cr
\widehat\psi_{\mathrm{FR}} &\colon \mathrm{otp}(F(\Omega))\to\Omega,
&\widehat\psi_{\mathrm{FR}}(\alpha_t)&=\psi_{\mathrm{FR}}(t).
\end{aligned}
```

첫 글자에 임의의 가산 순서수를 적을 수 있으므로 이미 $`\alpha_{J_0}\ge\Omega`$이다. 한편 붕괴값은 다음과 같이 항상 가산이다.

### 최솟값의 존재

$`t`$를 고정하고 앞선 단어들의 붕괴값이 정해졌다고 하자. 다음 반복으로도 정의에 나오는 최솟값을 얻을 수 있다.

```math
\begin{aligned}
b_0 &= \mathrm{need}(t), \cr
b_{n+1} &= \sup\{\psi(s)+1\mid s\in S_t(b_n)\}, \cr
\psi(t) &= \sup_{n\lt\omega} b_n.
\end{aligned}
```

가산인 $`b`$에 대해 $`S_t(b)`$는 가산이다. 자연수와 $`b`$ 미만의 순서수와 빈칸으로 이루어진 유한 단어만 쓰기 때문이다. 따라서 각 단계와 그 상한 $`B=\sup_{n\lt\omega}b_n`$는 가산이다.

$`s\in S_t(B)`$라 하자. 지지집합이 유한하므로 $`\mathrm{need}(s)`$는 0이거나 후속 순서수다. 따라서 $`\mathrm{need}(s)\le B`$이면 어떤 $`n`$에 대해 $`\mathrm{need}(s)\le b_n`$이다. 이때 $`\psi(s)\lt b_{n+1}\le B`$이므로 $`B`$는 정의의 조건을 만족한다. 반대로 조건을 만족하는 임의의 $`b`$에 대해 귀납법으로 $`b_n\le b`$을 얻는다. 따라서 $`B`$가 최솟값이다.

### 뿌리의 극한

뿌리의 지지집합은 비어 있으므로 $`\psi(J_h)\lt\psi(J_{h+1})\lt\psi(J_\omega)`$이다. 반대로 $`b=\sup_{h\lt\omega}\psi(J_h)`$라 하자. $`s\in S_{J_\omega}(b)`$이면 충분히 큰 $`h`$에 대해 $`s\lt_F J_h`$와 $`K(s)\lt\psi(J_h)`$가 동시에 성립한다. 따라서 $`\psi(s)\lt\psi(J_h)\lt b`$이다. $`b`$는 마지막 점의 후보이므로 $`\psi(J_\omega)=b`$을 얻는다.

## 4. 유한 항에 의한 표기

### 작은 값의 예

$`h`$가 0일 때 처음 두 데이터 0과 1은 각각 $`\pi(0,0)`$과 $`\pi(0,1)`$로, 둘 다 너비가 0인 도식이다. 증명을 시작할 가정이 없어 $`B' \lt B`$를 얻을 수 없으므로 어느 단어도 연장할 수 없다. 층수를 생략하고 데이터 $`d`$와 적어 둔 값 $`x`$를 가진 한 글자 단어를 $`[d,x]`$로 쓴다.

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

$`u=(i,\langle(d_j,a_j)\rangle_{j\lt\ell})`$라 하자. 빈칸은 그대로 두고 적혀 있는 항을 각각 그 값으로 바꾼 뒤 붕괴시킨다.

```math
\begin{aligned}
V(\bot)&=\bot,\cr
V(P(u))&=\psi\bigl(i,\langle(d_j,V(a_j))\rangle_{j\lt\ell}\bigr),\cr
\mathrm{sub}(u)&=\{a_j\mid j\lt\ell,\ a_j\ne\bot\}.
\end{aligned}
```

$`V(P(u))\lt V(P(v))`$를 $`P(u)\lt P(v)`$로 줄여 쓴다. 다음 재귀식으로 비교할 수 있다.

```math
\begin{aligned}
P(u) \lt P(v) \iff {}&
\bigl(u \lt_F v \land \forall a \in \mathrm{sub}(u)\, (a \lt P(v))\bigr) \cr
&{}\lor \bigl(\exists b \in \mathrm{sub}(v)\, (P(u)=b \lor P(u) \lt b)\bigr).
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
\psi(J_h) \lt \mathrm{otp}(\mathrm{OT}_h) \le \psi(J_{h+1}).
```

왼쪽 부등식은 빈틈이 없다는 사실과 뿌리 자체를 나타내는 항에서 나온다. 오른쪽은 모든 인수가 $`J_{h+1}`$보다 작으므로 항에 대한 구조적 귀납법으로 얻는다. 정확히 $`\psi(J_h)`$ 미만의 시작 구간을 얻으려면 어떤 위치에도 $`J_h`$를 허용하지 않고 모든 인수를 $`J_h`$ 미만으로 제한하면 된다.

## 부록

### 하강 증명의 부호화

1절의 집합 $`\mathcal C_h(D,E)`$를 구체적으로 정의한다. 점을 나타내는 자연수는 기호의 번호이다. 번호의 대소 관계와 증명 안에서 도출하는 점의 순서를 구별한다.

### 점과 명제

상계 $`B`$의 번호를 0, 점 $`c_i`$의 번호를 $`1+p(0,i)`$로 둔다. 이하 점과 그 번호를 같은 문자로 쓴다. 유한 반영을 한 번 요청할 때 다음과 같이 쓴다.

```math
r=(n,a,b,u,v,f,g),\qquad
X_i=\beta(f,i)\ (i\lt u),\qquad
Y_j=\beta(g,j)\ (j\lt v)
```

$`u,v`$는 각각 $`X,Y`$의 길이이다. 요청의 번호 $`q_r`$와 복사한 각 점의 번호를 다음과 같이 정한다.

```math
\begin{aligned}
q_r &= p(n,p(a,p(b,p(p(u,f),p(v,g))))), \cr
Y'_j &= 1+p(1,p(q_r,j)) \qquad (j\lt v).
\end{aligned}
```

열의 부호 $`f,g`$를 포함한 일곱 성분이 모두 일치할 때 두 요청이 같다고 한다. 요청을 쓰려면 각 $`j\lt v`$에 대해 다음 **번호의 대소 조건**도 만족해야 한다.

```math
\max\bigl(\{a,b\}\cup\{X_i\mid i\lt u\}\cup\{Y_i\mid i\lt v\}\bigr)
\lt Y'_j.
```

예를 들어 $`Y'_j`$의 번호는 $`a`$의 번호보다 크지만, 점의 순서에서는 $`Y'_j\lt a`$를 도출한다.

순서와 각 층의 변을 $`\prec_s`$로 묶어 쓴다. $`P_r`$는 요청 $`r`$에 대한 1절의 공통 전제이다. 명제 $`\varphi`$의 번호를 $`[\varphi]`$로 쓴다.

```math
\begin{aligned}
x\prec_0 y &\iff x\lt y, \cr
x\prec_{k+1} y &\iff x\mathrel{◁}_k y, \cr
[x\prec_s y] &= p(0,p(s,p(x,y))), \cr
[P_r] &= p(1,q_r).
\end{aligned}
```

### 추론의 기록

증명의 $`t`$번째 줄에 결론 $`\varphi_t`$와 사용한 규칙 및 인수를 나타내는 유한열 $`L_t`$를 기록한다. 표에서 $`r`$은 일곱 성분을 차례로 나열한 것이다. 오른쪽 칸에서 요구하는 명제는 $`t`$번째 줄보다 앞에 나타나야 한다. 각 첨자는 해당 열의 범위 안에 있어야 한다.

| $`L_t`$ | $`\varphi_t`$ | 필요한 조건 또는 앞선 줄 |
| --- | --- | --- |
| $`(0,i,j)`$ | $`c_i\lt c_j`$ | $`i\lt j\lt w`$ |
| $`(1,i)`$ | $`c_i\lt B`$ | $`i\lt w`$ |
| $`(2,k,i,j)`$ | $`c_i\mathrel{◁}_k c_j`$ | $`(i,j)\in A_k(D)`$ |
| $`(3,s,x,y,z)`$ | $`x\prec_s z`$ | $`x\prec_s y,\ y\prec_s z`$ |
| $`(4,k,x,y)`$ | $`x\lt y`$ | $`x\mathrel{◁}_k y`$ |
| $`(5,r)`$ | $`P_r`$ | $`a\mathrel{◁}_n b`$, 모든 성분의 위치 조건, 번호의 대소 조건 |
| $`(6,r,i,j,X_i)`$ | $`X_i\lt Y'_j`$ | $`P_r`$ |
| $`(7,r,j)`$ | $`Y'_j\lt a`$ | $`P_r`$ |
| $`(8,r,i,j,X_i,Y_j,k)`$ | $`X_i\mathrel{◁}_k Y'_j`$ | $`P_r,\ X_i\mathrel{◁}_k Y_j`$ |
| $`(9,r,i,j,Y_i,Y_j,s)`$ | $`Y'_i\prec_s Y'_j`$ | $`P_r,\ Y_i\prec_s Y_j`$ |
| $`(10,r,j,Y_j,m)`$ | $`Y'_j\mathrel{◁}_m a`$ | $`P_r,\ Y_j\mathrel{◁}_m b,\ m\lt n`$ |

### 증명 전체의 부호

유한열의 부호를 $`\lambda`$로 쓴다. $`x::L`$은 $`L`$의 맨 앞에 $`x`$를 붙인 열이다.

```math
\lambda(())=0,\qquad
\lambda(x::L)=1+\pi(x,\lambda(L)).
```

$`N`$줄로 된 증명의 각 결론을 수 $`d`$에, 하강한 도식 $`E`$의 각 점의 라벨을 수 $`l`$에 기록한다. 여기서는 $`w'=\mathrm{width}(E)`$로 쓴다.

```math
\begin{aligned}
\beta(d,t)&=[\varphi_t] && (t\lt N), \cr
\beta(l,i)&=z_i && (i\lt w'), \cr
T&=\lambda\bigl((\lambda(L_t))_{t\lt N}\bigr), \cr
c&=\pi(N,\pi(d,\pi(l,\pi(B',T)))).
\end{aligned}
```

$`\mathcal C_h(D,E)`$는 각 줄이 위 표의 조건을 만족하고 $`\Gamma=(\varphi_t)_{t\lt N}`$와 $`B',(z_i)_{i\lt w'}`$가 1절의 하강 조건 네 가지를 만족할 때 얻는 모든 $`c`$의 집합이다. 줄 수나 인수 개수가 맞지 않는 부호는 제외한다.

앞선 줄에 명제 $`\varphi`$가 있는지는 $`\exists i\lt t\ (\beta(d,i)=[\varphi])`$로 판정할 수 있다. 각 규칙의 인수는 $`L_t`$에 들어 있고, 열의 모든 성분에 대한 검사도 그 길이로 제한된다. 따라서 $`c\in\mathcal C_h(D,E)`$는 원시 재귀적으로 판정할 수 있다.

---

[개요](../README-ko.md) | [상계](02-upper.md) | [하계](03-lower.md)
