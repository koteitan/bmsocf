[← Back](https://github.com/koteitan/bmsocf) | [Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# An ordinal collapsing function for $`\lvert Z_2\rvert`$ via finite reflection inspired by the Bashicu Matrix System

We proved the following equality in Lean. FR stands for finite reflection.

```math
\lvert Z_2\rvert
= \psi_{\mathrm{FR}}(J_\omega)
= \sup_{h \lt \omega} \psi_{\mathrm{FR}}(J_h).
```

$`J_h`$ is the root of a tree of reflections of finite diagrams with $`h`$ layers. The tree is defined independently of the matrices and expansion rules of the Bashicu Matrix System (BMS). Allowing arbitrary countable ordinals as annotations gives a large well-order. The collapse uses these annotations to assign a countable ordinal to each argument.

## Chapters

1. [Definitions and the collapsing function](en/01-def.md) — Finite reflection, the word order and finite terms
2. [Upper bound](en/02-upper.md) — Coding the terms and proving the minimum principle in second-order arithmetic
3. [Lower bound](en/03-lower.md) — Bounding BM4 positions by the ranks of finite diagrams

**Main theorem.** `FR.upper` in [Upper.lean](Upper.lean) proves the upper bound and `FR.lower` in [FiniteReflection.lean](FiniteReflection.lean) proves the lower bound. Together they give the first equality, `FR.equality`. The second is `FR.limit`.

We use the definition of $`\lvert Z_2\rvert`$ in [Z2BM4.Presentation and z2Ordinal](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Comparison.lean). Take the supremum of the order types of recursive linear orders on the natural numbers whose comparison has an arithmetic definition and whose minimum principle has a Hilbert proof in second-order arithmetic. The lower bound uses [z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Equality.lean) from the same project.

## Rechecking the proof

Place the linked revision of [apgoucher/z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0) in a sibling directory named `z2_eq_bm4` and build it first. The proof uses that project’s Lean 4.33.0-rc1 and Mathlib. Run the following from the root of this repository.

```sh
leanman build -C .
```

## References

### Papers

- Anton Freund, [Π¹₁-Comprehension as a Well-Ordering Principle](https://arxiv.org/pdf/1809.06759v3#page=2), *Advances in Mathematics* **355** (2019), 106767 — Definition 1.2 and the construction on pp. 6–7 give the Bachmann–Howard collapse conditions and the least closure used here.
- Rachel Hunter, [Well-Orderedness of the Bashicu Matrix System](https://arxiv.org/pdf/2307.04606v3), arXiv:2307.04606v3 (2024) — Definition 1.1 specifies the arrays and expansion rules. Theorem 2.7 proves that BMS is well-ordered.
- DH, 「Bashicu Matrix System ver. 4 の停止性と展開関係の整礎性」, 巨大数研究 Wiki (2026). [Paper PDF](https://googology.fandom.com/ja/wiki/%E3%83%95%E3%82%A1%E3%82%A4%E3%83%AB%3ABM4%28%E4%BD%9C%E6%88%90%E8%80%85%E6%83%85%E5%A0%B1%E4%BB%98%E3%81%8D%29.pdf), [Announcement](https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0%3ADeltaEta22223/BM4%E3%81%AE%E5%81%9C%E6%AD%A2%E6%80%A7%E8%A8%BC%E6%98%8E) — [bms-wo-sigma-1](https://github.com/koteitan/bms-wo-sigma-1/tree/a5fd68e4825e7134bd5624f930d8243574a73b79) uses DH’s definition of stable labels (Definition 18.1) and descent under expansion (Proposition 19.1).
- Toshiyasu Arai, [An ordinal analysis of Π<sub>N</sub>-Collection](https://arxiv.org/pdf/2311.12459v4#page=2), arXiv:2311.12459v4 (2025) — Theorem 1.4 inspired the supremum over finite levels. Arai includes dependent choice in his formulation of second-order arithmetic.

### Definitions and Lean formalizations

- BashicuHyudora, [BASIC言語による巨大数のまとめ](https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0%3ABashicuHyudora/BASIC%E8%A8%80%E8%AA%9E%E3%81%AB%E3%82%88%E3%82%8B%E5%B7%A8%E5%A4%A7%E6%95%B0%E3%81%AE%E3%81%BE%E3%81%A8%E3%82%81#%E3%83%90%E3%82%B7%E3%82%AF%E8%A1%8C%E5%88%97%E6%95%B0%28Bashicu_matrix_number%29) — Original description of BMS.
- Koteitan, [バシク行列の数式的定義](https://googology.fandom.com/ja/wiki/ユーザーブログ:Koteitan/バシク行列の数式的定義) — Definition of the parent relation used to determine column ancestry.
- koteitan, [bms-wo-sigma-1](https://github.com/koteitan/bms-wo-sigma-1/blob/a5fd68e4825e7134bd5624f930d8243574a73b79/Por/Reflection.lean#L47) — The finite reflection argument in `Por.reflect` inspired the rules for copying finite diagrams.
- Adam P. Goucher, [The proof-theoretic ordinal of Z₂ and the Bashicu matrix system](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0) — The Lean proof uses this project’s definition of the proof-theoretic ordinal, its descent certificates and its theorem `z2_eq_bm4`.

See [THIRD_PARTY.md](THIRD_PARTY.md) for the exact source revisions, Lean code adaptations and copyright notices.
