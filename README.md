[← Back](https://github.com/koteitan/bmsocf) | [Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# An ordinal collapsing function for $`\lvert Z_2\rvert`$ via finite reflection in BMS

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
