[← Back](../README.md) | [Chinese (Simplified)](../zh-hans/02-upper.md) | [Chinese (Traditional)](../zh-hant/02-upper.md) | [English](../en/02-upper.md) | [Japanese](../ja/02-upper.md) | [Korean](../ko/02-upper.md)

# 5. 상계 — $`\psi_{\mathrm{FR}}(J_\omega) \le \lvert Z_2\rvert`$

[개요](../README-ko.md) | [유한 반영과 붕괴 함수의 정의](01-def.md) | [하계](03-lower.md)

높이의 상한 $`h`$를 외부에서 하나 고정한다. 유한 항의 집합 $`\mathrm{OT}_h`$를 자연수 위의 재귀적 선형 순서에 매장하고, 그 순서의 최소 원소 원리에 대한 $`Z_2`$의 힐베르트 증명을 준다. $`h`$마다 별도의 증명을 만든다.

## 표준 자연수에서의 부호와 비교

$`\pi`$는 Mathlib의 `Nat.pair`이다. 항의 부호를 $`E`$, 단어의 부호를 $`Q`$, 빈칸 또는 항의 부호를 $`A`$로 쓴다.

```math
\begin{aligned}
E(P(i,u)) &= 1 + \pi(i,Q(u)), \cr
Q([]) &= 0, \cr
Q((n,a)::u) &= 1 + \pi(n,\pi(A(a),Q(u))), \cr
A(\bot) &= 0, \qquad A(t)=E(t).
\end{aligned}
```

$`E`$는 단사이며 적법한 항의 부호는 정확히 `Codes.Active h`를 만족하는 수다. 항의 비교, 단어의 비교, 단어에 적힌 모든 값이 주어진 항보다 작은지의 검사를 동시에 수행한다. 각 재귀 호출에서 두 입력 부호의 합이 줄어든다. 따라서 이 합이 작은 순서대로 계산한 표를 참조할 수 있다. [부록](01-def.md#하강-증명의-부호화)의 증명서 검사를 포함해 적법성 판정과 비교는 원시 재귀적이다.

적법한 항의 부호가 아닌 수를 자연수 순서로 앞에 놓고, 그 뒤에 적법한 항의 부호를 [4절](01-def.md)의 순서로 놓는다. 이 비교를 $`R_h`$라 하자. 빈칸을 나타내는 0은 모든 적법한 항보다 작다. 단어 중간에서는 남은 단어와 함께 직전 도식의 부호도 가지고 다닌다. 단어의 처음과 중간에서 같은 수를 다르게 해석하기 때문이다.

## 산술식에 붙이는 조건

원시 재귀 함수와 관계를 산술식으로 나타낸다. 임의의 모형에서 함수의 출력을 하나로 정하기 위해 출력 후보가 있으면 가장 작은 것을 고르고 없으면 0으로 둔다. 표준 자연수에서는 원래 함수와 일치한다.

`Tables.termLaws`와 `Tables.pathLaws`의 논리곱을 $`G_h`$라 하자. 둘 다 수에 대해서만 양화한다. 전자는 부분항의 부호가 더 작다는 조건, 층수의 상한, [4절](01-def.md)의 비교 규칙 등을 나타낸다. 후자는 각 $`i\le h`$에 대해 단어의 비교를 첫 글자와 나머지의 비교로 나눌 수 있고, 도식이 `Forward`를 만족하며, 다음 도식으로의 하강에 `Accepted`가 성립할 것 등을 요구한다. 자연수 위의 순서를 나타내는 산술식을 다음과 같이 택한다.

```math
\widehat R_h(x,y) \iff G_h \land R_h(x,y).
```

표준 자연수에서 $`G_h`$가 성립함을 `Codes.Fits.sound`로 증명했다. 따라서 이 식은 표준 자연수에서 재귀적 선형 순서를 나타낸다. $`G_h`$가 거짓인 모형에서는 비교 관계가 비어 있으므로 공집합이 아닌 모든 집합에 극소 원소가 있다. 이하에서는 $`G_h`$가 참인 모형을 다룬다.

## 모형 내부의 극소 원소

임의의 헨킨 모형을 택한다. 이하 모든 집합은 모형의 집합 변수 범위에서 취하고, 필요한 집합의 존재는 내포 공리로 보인다. $`R=R_h`$로 줄여 쓴다.

1. $`A`$를 극소 원소가 없는 어떤 집합에도 속하지 않는 수들의 집합이라 하자. 즉, 각 원소가 같은 집합 안에 선행 원소를 갖는 집합들을 모두 제외한다. $`A`$는 아래로 닫혀 있다. 실제로 $`y\,R\,x`$이고 $`y`$를 포함하는 반례 집합이 있으면 거기에 $`x`$를 더해도 반례다. $`A`$ 위의 $`R`$은 정의에 의해 정초적이다.
2. 직접 부분항이 모두 $`A`$에 속하는 항으로 제한한다. 극소 원소가 없는 비어 있지 않은 단어 집합이 있다고 하자. 빈 단어를 제외하고 데이터의 수와 적힌 값을 차례로 최소화하여 이 첫 글자를 가진 단어만 남긴다. 첫 글자를 제거한 나머지 단어의 집합에도 극소 원소가 없다. 이런 반례를 갖는 도식을 내포 공리로 모두 모은다. [1절](01-def.md)에 따라 극소 도식을 고르면 같은 조작으로 또 하강할 수 있어 모순이다. 층수를 먼저 최소화하면 인수의 비교에서도 극소 원소를 얻는다.
3. $`A`$에 속하지 않는 수가 있다면 그중 자연수 순서로 가장 작은 수의 직접 부분항은 모두 $`A`$에 속한다. 이 제약을 만족하면서 $`A`$에 속하지 않는 것 중 인수가 극소인 $`y`$를 고른다. 인수를 비교할 때도 항이 아닌 수는 맨 앞에 자연수 순서로 놓는다.
4. $`x\,R\,y`$이고 $`x\notin A`$인 $`x`$ 중 자연수 순서로 가장 작은 것을 택한다. 비교식의 둘째 조건이면 $`A`$의 하방 닫힘에 모순된다. 첫째 조건이면 $`x`$의 직접 부분항은 모두 $`y`$보다 작고 부호도 $`x`$보다 작아서 $`A`$에 속한다. 그러면 $`x`$ 자체가 $`y`$의 선택에 모순된다. 항이 아닌 경우에도 맨 앞의 자연수 순서에서 같은 모순을 얻는다.

이로써 모든 모형에서 극소 원소가 존재한다. 두 종류의 변수를 갖는 일차 논리의 완전성에 의해 `Tables.proof`가 힐베르트 증명을 준다. `FR.covered`는 각 단편을 이 순서 표현에 매장한다. [4절](01-def.md)의 결과와 합치면 다음을 얻는다.

```math
\begin{aligned}
\psi(J_h) &\lt \mathrm{otp}(\mathrm{OT}_h) \le \lvert Z_2\rvert, \cr
\psi(J_\omega) &= \sup_{h\lt\omega}\mathrm{otp}(\mathrm{OT}_h)
\le \lvert Z_2\rvert.
\end{aligned}
```

## Lean 형식화

[1~4절](01-def.md)의 정의와 상계 증명에 쓰는 파일을 정리한다.

| 파일 | Lean으로 검증한 내용 |
| --- | --- |
| [Collapse.lean](../Collapse.lean) | 유한 지지집합의 상계와 가산성 조건을 갖는 일반 정렬 순서에서의 $`\psi`$의 정의, 닫힘과 최소성, 비교식, 단사성, 빈틈이 없음, 뿌리의 극한, 단어의 극소 원소 `kb_min`, 항의 정초성을 위한 귀납법 `terms_wf` |
| [FiniteReflection.lean](../FiniteReflection.lean) | 증명서와 하강의 대응 `step_iff`, 구체적인 $`F(\Omega)`$의 정초성 `head_wf`, 붕괴 함수 `psiFR`, 뿌리의 극한 `limit`, [6절](03-lower.md)의 하계 `FR.lower` |
| [Terms.lean](../Terms.lean) | 유한 항 $`\mathrm{OT}_h`$와 값의 유일성, 4절의 순서형 상계와 하계 `root_lt_type` 및 `type_le_next`, 모든 단편의 상한 `sup_types`, 단편의 매장으로 상계를 얻는 `upper_of_covered` |
| [Compare.lean](../Compare.lean) | 유한 항 비교 함수 `before`와 적법한 항에서 비교 결과가 순서수의 대소와 일치한다는 `before_iff` |
| [Internal.lean](../Internal.lean) | 모형 내부에서 도식에서 단어로, 단어에서 항으로 극소 원소 원리를 옮기는 `words`, `terms`, `minimum` |
| [Arithmetic.lean](../Arithmetic.lean) | 수의 함수와 조건을 산술식으로 표현하고 각 모형에서의 해석을 증명 |
| [Guard.lean](../Guard.lean) | 조건을 붙인 비교의 최소 원소 원리 `guarded_minimum`, 힐베르트 증명 `Tables.proof`, `Presentation` 구성 |
| [Primitive.lean](../Primitive.lean) | 원시 재귀적 표의 구성과 산술식으로의 변환 |
| [Checker.lean](../Checker.lean) | 11개 규칙의 수치 검사, 증명서와의 동치성 `verify_iff`, 원시 재귀성 `verifyPR` |
| [Codes.lean](../Codes.lean) | 유한 항의 부호, 적법성의 양방향 `names_active`와 `active_names`, 비교의 일치 `lt_iff` |
| [Recursive.lean](../Recursive.lean) | 수로 부호화한 적법성 판정과 비교의 원시 재귀성 `activePR`, `ltPR`, `lexPR` |
| [Upper.lean](../Upper.lean) | 각 단편의 매장 `FR.covered`, 상계 `FR.upper`, 주정리 `FR.equality` |

[부록의 증명서](01-def.md#하강-증명의-부호화)에 쓰인 규칙 번호와 [FiniteReflection.lean](../FiniteReflection.lean#L42-L68)의 대응은 다음과 같다.

| 번호 | 역할 | 줄의 종류 |
| --- | --- | --- |
| 0–2 | 초기 가정 읽기 | `order`, `bounded`, `ancestor` |
| 3–4 | 추이율 적용 및 변에서 순서 도출 | `trans`, `forget` |
| 5 | 유한 반영의 공통 전제 $`P`$ 확인 | `prepare` |
| 6–10 | 복사본의 위치와 변 도출 | `prefixOrder`, `imageBound`, `prefixRow`, `inside`, `boundary` |

복사본 내부의 순서와 변의 보존은 모두 `inside`에서 다룬다. 규칙과 하강의 정의는 [CertificateSyntax.lean](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateSyntax.lean)의 `Rule`과 `Accepted`를 따른다.

[1절의 정초성 논증](01-def.md#정초성의-근거)에서 공통 상계에는 [CertificateRank.initial](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateRank.lean#L26)을, 상계를 낮추는 데에는 [CertificateTraceSound.transfer](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateTraceSound.lean#L50)를 쓴다. [Reflection.internalMinimum](../Reflection.lean)은 모형 안에 극소 원소가 존재함을 보인다.

여기서 재귀성은 Lean의 `PrimrecRel`이나 `ComputablePred`로 증명한 것이다. `Compare.lean`의 `before`는 직접 실행할 수 있다. 증명서 검사와 적법성은 명제로 정의했으며 별도의 검사 실행 파일은 포함하지 않는다.

## 관련 구성

- [bms-wo-sigma-1의 Por.reflect](https://github.com/koteitan/bms-wo-sigma-1/blob/a5fd68e4825e7134bd5624f930d8243574a73b79/Por/Reflection.lean)는 내부의 변과 낮은 층의 위쪽 끝점에 관한 술어를 하나의 유한 도식으로 반영한다. 1절에서는 이 중 긍정적인 정보를 사용했다. $`Y`$에 중복이 있으면 서로 다른 점들을 오름차순으로 반영한 후 원래 첨자로 되돌리면 된다. 고정된 $`h`$에서의 증명 가능성에는 `z2_eq_bm4`의 유한 층 해석을 썼다. 두 관계의 외연이 같다고 가정하지 않는다.
- 붕괴 조건은 [Freund, Π¹₁-Comprehension as a Well-Ordering Principle, 정의 1.2와 명제 2.6](https://arxiv.org/pdf/1809.06759)의 Bachmann–Howard 유형이다. 여기서는 유한 반영의 증명서를 갖는 하강열을 입력으로 삼고 글자에 적힌 값 중 빈칸을 제외한 것들로 지지집합을 구성한다.
- 유한 단계를 외부에서 고정하고 그 상한을 취하는 방식은 [아라이 논문의 정리 1.4](https://arxiv.org/pdf/2311.12459#page=2)와 [oa-of-pi-n-collection-lean의 대응표](https://github.com/koteitan/oa-of-pi-n-collection-lean/blob/04b889b95cc7d6f319b3175add67936b1acb0b2e/notes/00-paper-map.md)를 참고했다. 해당 논문은 $`Z_2`$에 종속 선택 공리를 포함한다. 여기서는 이론을 [Item1SchemaChallenge.Z2](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/SchemaChallenge.lean)로 고정한다. $`J_h`$와 아라이의 $`I_N`$ 사이의 대응이나 두 $`\psi`$ 함수의 단계별 일치를 주장하지 않는다.

---

[개요](../README-ko.md) | [유한 반영과 붕괴 함수의 정의](01-def.md) | [하계](03-lower.md)
