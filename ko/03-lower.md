[← Back](../README.md) | [Chinese (Simplified)](../zh-hans/03-lower.md) | [Chinese (Traditional)](../zh-hant/03-lower.md) | [English](../en/03-lower.md) | [Japanese](../ja/03-lower.md) | [Korean](../ko/03-lower.md)

# 6. BMS에 의한 하계 — $`\lvert Z_2\rvert \le \psi_{\mathrm{FR}}(J_\omega)`$

[개요](../README-ko.md) | [유한 반영과 붕괴 함수의 정의](01-def.md) | [상계](02-upper.md)

여기서 처음으로 BM4의 전개를 쓴다. 거대수를 정하는 활성화 함수와 무관하게 임의의 자연수에 대해 행렬을 실제로 바꾸는 모든 전개를 다룬다. 순서형은 영행을 제거한 [GeneratedArray](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation/BMS/WellFoundedness.lean)와 `GeneratedStrictDescent`를 이용해 비교한다.

행 수가 $`h`$ 이하인 행렬 $`M`$의 각 열을 왼쪽부터 차례로 도식 $`D_h(M)`$의 점으로 삼는다. [1절](01-def.md#도식과-초기-가정)의 초기 변 집합 $`A_k(D_h(M))`$에는 $`j`$번째 열에서 출발하여 $`k`$번째 행의 부모를 한 번 이상 따라가면 $`i`$번째 열에 도달하는 모든 쌍 $`(i,j)`$을 넣는다. 부모의 정의는 Koteitan의 「바시쿠 행렬의 수학적 정의」를 따른다. 행과 열은 0부터 세며, 존재하지 않는 행의 초기 변 집합은 공집합으로 둔다.

전개해도 행 수는 늘어나지 않는다. [expansionAccepted](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/StandardCertificate.lean)에 따라 전개로 행렬이 실제로 바뀔 때마다 다음을 증명할 수 있다.

```math
D_h(M[n]) \lt_h D_h(M)
```

여기서 쓰는 반영은 [1절](01-def.md)의 동시 복사다. 나쁜 부분의 각 열을 따로 반영하면 열 사이의 변이 보존된다는 보장이 없다.

$`\rho_h(D) = \sup \{\rho_h(E)+1 \mid E \lt_h D\}`$로 둔다. 생성된 행렬 $`M`$의 BM4에서의 위치를 $`\mathrm{pos}(M)`$라 하면 다음이 성립한다.

```math
\mathrm{pos}(M) \le \rho_h(D_h(M)).
```

실제로 $`M`$보다 작은 행렬은 행렬이 실제로 바뀌는 전개를 유한 번 반복하여 얻을 수 있다. 따라서 그 도식의 랭크가 엄격히 작다. $`M`$에 대한 정초 귀납법으로 결론이 따른다.

한편 $`D`$로 끝나고 모든 칸이 비어 있는 임의의 적법한 단어 $`t`$에 대해 $`\rho_h(D) \le \psi(t)`$이다. 임의의 $`E \lt_h D`$에 대해 증명을 하나 붙여 단어를 연장할 수 있다. 연장한 단어는 $`t`$보다 작고 지지집합이 비어 있으므로 붕괴값도 엄격히 작다. 따라서 $`D`$에 대한 정초 귀납법을 쓸 수 있다. 특히 $`D`$ 만으로 된 단어는 뿌리보다 작다. $`h`$ 층 도식의 집합을 $`\mathcal D_h`$라 쓰면 다음을 얻는다.

```math
\begin{aligned}
\lvert Z_2\rvert &= \mathrm{otp}(\mathrm{BM4}) \cr
&\le \sup_{h \lt \omega}\ \sup_{D \in \mathcal D_h} \bigl(\rho_h(D)+1\bigr) \cr
&\le \sup_{h \lt \omega} \psi(J_h) \cr
&= \psi(J_\omega).
\end{aligned}
```

[5절](02-upper.md)과 합치면 주정리의 등식이 나온다. 도중에 나타나는 도식 랭크의 상한도 같은 값이다. 개별 행렬의 위치와 특정 단어의 붕괴값이 항상 일치하는 것은 아니다.

## 주정리와 따름정리

`FR.equality`, `FR.roots_eq`, `FR.height_eq`, `FR.sup_types`에 의해 6절의 도식 랭크의 상한 $`\delta`$를 포함해 다음이 성립한다.

```math
\begin{aligned}
\lvert Z_2\rvert &= \delta = \psi_{\mathrm{FR}}(J_\omega) \cr
&= \sup_{h \lt \omega} \psi_{\mathrm{FR}}(J_h) \cr
&= \sup_{h \lt \omega} \mathrm{otp}(\mathrm{OT}_h).
\end{aligned}
```

또한 `FR.fragment_lt`에 의해 개별 단편의 순서형은 모두 $`\lvert Z_2\rvert`$ 미만이다. `#print axioms FR.equality`의 출력은 `propext`, `Classical.choice`, `Quot.sound`뿐이다.

## Lean 형식화

| 파일 | Lean으로 검증한 내용 |
| --- | --- |
| [Reflection.lean](../Reflection.lean) | 표준 모형의 모든 도식에 대한 정초성 `step_wf`, 임의의 모형 내부의 극소 원소 `internalMinimum`, BM4 위치의 평가 `position_le`, $`\mathrm{z2Ordinal} \le \mathrm{height}`$을 보이는 `lower`, 단어의 값으로 랭크를 제한하는 충분조건 `pathBound` |

---

[개요](../README-ko.md) | [유한 반영과 붕괴 함수의 정의](01-def.md) | [상계](02-upper.md)
