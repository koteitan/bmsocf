[← Back](https://github.com/koteitan/bmsocf) | [Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# BMS에서 착안한 유한 반영으로 정의한 $`\lvert Z_2\rvert`$의 순서수 붕괴 함수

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

## 참고 문헌

### 논문

- Anton Freund, [Π¹₁-Comprehension as a Well-Ordering Principle](https://arxiv.org/pdf/1809.06759v3#page=2), *Advances in Mathematics* **355** (2019), 106767 — 정의 1.2의 Bachmann–Howard형 붕괴 조건과 6–7쪽의 최소 폐포 구성을 사용했다.
- Rachel Hunter, [Well-Orderedness of the Bashicu Matrix System](https://arxiv.org/pdf/2307.04606v3), arXiv:2307.04606v3 (2024) — 정의 1.1은 행렬과 전개 규칙을 정의하고 정리 2.7은 BMS가 정렬 순서임을 증명한다.
- DH, 「Bashicu Matrix System ver. 4 の停止性と展開関係の整礎性」, 巨大数研究 Wiki (2026). [논문 PDF](https://googology.fandom.com/ja/wiki/%E3%83%95%E3%82%A1%E3%82%A4%E3%83%AB%3ABM4%28%E4%BD%9C%E6%88%90%E8%80%85%E6%83%85%E5%A0%B1%E4%BB%98%E3%81%8D%29.pdf), [발표 블로그 글](https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0%3ADeltaEta22223/BM4%E3%81%AE%E5%81%9C%E6%AD%A2%E6%80%A7%E8%A8%BC%E6%98%8E) — [bms-wo-sigma-1](https://github.com/koteitan/bms-wo-sigma-1/tree/a5fd68e4825e7134bd5624f930d8243574a73b79)에서는 안정 라벨의 정의(정의 18.1)와 전개에 따른 하강(명제 19.1)을 사용한다.
- Toshiyasu Arai, [An ordinal analysis of Π<sub>N</sub>-Collection](https://arxiv.org/pdf/2311.12459v4#page=2), arXiv:2311.12459v4 (2025) — 정리 1.4를 참고하여 유한 단계에서 얻은 값들의 상한을 취했다. Arai의 이차 산술에는 종속 선택 공리가 포함된다.

### 정의와 Lean 형식화

- BashicuHyudora, [BASIC言語による巨大数のまとめ](https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0%3ABashicuHyudora/BASIC%E8%A8%80%E8%AA%9E%E3%81%AB%E3%82%88%E3%82%8B%E5%B7%A8%E5%A4%A7%E6%95%B0%E3%81%AE%E3%81%BE%E3%81%A8%E3%82%81#%E3%83%90%E3%82%B7%E3%82%AF%E8%A1%8C%E5%88%97%E6%95%B0%28Bashicu_matrix_number%29) — BMS의 원래 정의.
- Koteitan, [バシク行列の数式的定義](https://googology.fandom.com/ja/wiki/ユーザーブログ:Koteitan/バシク行列の数式的定義) — 열 사이의 조상 관계를 구하는 데 쓰는 부모의 정의.
- koteitan, [bms-wo-sigma-1](https://github.com/koteitan/bms-wo-sigma-1/blob/a5fd68e4825e7134bd5624f930d8243574a73b79/Por/Reflection.lean#L47) — 유한 도식의 복사 규칙은 `Por.reflect`의 유한 반영에서 착안했다.
- Adam P. Goucher, [The proof-theoretic ordinal of Z₂ and the Bashicu matrix system](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0) — 이 프로젝트의 증명론적 순서수 정의, 하강 증명서, 정리 `z2_eq_bm4`를 Lean 증명에 사용했다.

참조한 버전, Lean 코드 수정 내역과 저작권 표기는 [THIRD_PARTY.md](THIRD_PARTY.md)에 정리했다.
