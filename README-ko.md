[← Back](https://github.com/koteitan/bmsocf) | [Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# BMS의 유한 반영으로 정의한 $`\lvert Z_2\rvert`$의 순서수 붕괴 함수

다음 등식을 Lean으로 증명했다. FR은 유한 반영(finite reflection)을 뜻한다.

```math
\lvert Z_2\rvert
= \psi_{\mathrm{FR}}(J_\omega)
= \sup_{h \lt \omega} \psi_{\mathrm{FR}}(J_h).
```

$`J_h`$는 $`h`$ 개 층으로 이루어진 유한 도식을 반영하는 나무의 뿌리다. 나무를 구성할 때는 Bashicu Matrix System(BMS)의 행렬이나 전개 규칙을 쓰지 않는다. 각 지점에 임의의 가산 순서수를 적어 큰 정렬 순서를 만든다. 붕괴 함수는 적어 둔 값을 참조하여 각 인수에 가산 순서수를 대응시킨다.

## 목차

1. [유한 반영과 붕괴 함수의 정의](ko/01-def.md) — 유한 반영, 단어의 순서, 유한 항에 의한 표기
2. [상계](ko/02-upper.md) — 항의 부호화와 이차 산술에서의 최소 원소 원리 증명
3. [하계](ko/03-lower.md) — 유한 도식의 랭크를 이용한 BM4 위치의 평가

**주정리** [Upper.lean](Upper.lean)의 `FR.upper`가 상계를, [FiniteReflection.lean](FiniteReflection.lean)의 `FR.lower`가 하계를 증명한다. 둘을 합친 `FR.equality`가 첫 번째 등식을, `FR.limit`가 두 번째 등식을 준다.

여기서 $`\lvert Z_2\rvert`$의 정의는 [Z2BM4.Presentation과 z2Ordinal](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Comparison.lean)을 따른다. 자연수 위의 재귀적 선형 순서 중 비교가 산술식으로 주어지고 최소 원소 원리를 이차 산술의 힐베르트 체계에서 증명할 수 있는 것들을 택한다. 이들의 순서형의 상한을 취한다. 하계에는 같은 프로젝트의 [z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Equality.lean)를 사용한다.

## 증명 다시 검사하기

[apgoucher/z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0)의 링크된 리비전을 이 저장소와 같은 상위 디렉터리의 `z2_eq_bm4`에 놓고 먼저 빌드한다. 검증에는 그 프로젝트의 Lean 4.33.0-rc1과 Mathlib을 사용했다. 이 저장소의 루트에서 다음을 실행한다.

```sh
leanman build -C .
```
