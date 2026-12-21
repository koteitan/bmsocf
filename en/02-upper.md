[← Back](../README.md) | [Chinese (Simplified)](../zh-hans/02-upper.md) | [Chinese (Traditional)](../zh-hant/02-upper.md) | [English](../en/02-upper.md) | [Japanese](../ja/02-upper.md) | [Korean](../ko/02-upper.md)

# 5. Upper bound — $`\psi_{\mathrm{FR}}(J_\omega) \le \lvert Z_2\rvert`$

[Overview](../README.md) | [Definitions and the collapsing function](01-def.md) | [Lower bound](03-lower.md)

Fix the height bound $`h`$ externally. We embed the finite terms $`\mathrm{OT}_h`$ into a recursive linear order on the natural numbers and give a Hilbert proof in $`Z_2`$ of its minimum principle. Each $`h`$ gets a separate proof.

## Codes and comparison on the standard natural numbers

Write $`\pi`$ for Mathlib’s `Nat.pair`. Use $`E`$ for term codes, $`Q`$ for word codes and $`A`$ for the code of a blank or a term.

```math
\begin{aligned}
E(P(i,u)) &= 1 + \pi(i,Q(u)), \cr
Q([]) &= 0, \cr
Q((n,a)::u) &= 1 + \pi(n,\pi(A(a),Q(u))), \cr
A(\bot) &= 0, \qquad A(t)=E(t).
\end{aligned}
```

The map $`E`$ is injective. The codes of legal terms are precisely the numbers satisfying `Codes.Active h`. We compute term comparison, word comparison and the test that every annotation in a word is below a given term by joint recursion. Each call decreases the sum of the two input codes, so we can look up earlier entries in a table ordered by this sum. Validity and comparison, including the certificate check in the [appendix](01-def.md#encoding-proofs-of-descent), are primitive recursive.

Put all numbers that do not code legal terms first, in natural order. Follow them by the codes of legal terms in the order of [§4](01-def.md). Call this comparison $`R_h`$. The blank code 0 precedes every legal term. When reading a suffix we carry the code of the previous diagram, since a number is interpreted differently at the start of a word and later in it.

## The arithmetic guard

Represent primitive recursive functions and relations by arithmetic formulas. To specify a unique output in any model, choose the least candidate if one exists and zero otherwise. On standard inputs in the standard model this agrees with the original function.

Let $`G_h`$ be the conjunction of `Tables.termLaws` and `Tables.pathLaws`. Both quantify only over numbers. The former requires smaller codes for subterms, a bound on the layer count and the comparison rule of [§4](01-def.md). For every $`i\le h`$, the latter requires that comparison split into a first-letter and a tail comparison, that diagrams satisfy `Forward` and that each descent to the next diagram satisfy `Accepted`. We use the arithmetic formula

```math
\widehat R_h(x,y) \iff G_h \land R_h(x,y).
```

`Codes.Fits.sound` proves $`G_h`$ in the standard model, so the formula defines a recursive linear order there. In any model where $`G_h`$ is false the comparison is empty, and every nonempty set has a minimal element. It remains to consider models satisfying $`G_h`$.

## Minimal elements inside a model

Fix a Henkin model. All sets below range over its set sort. Comprehension supplies the sets needed in the proof. Write $`R=R_h`$.

1. Let $`A`$ consist of the numbers belonging to no set without a minimal element. Equivalently, exclude every set in which each member has a predecessor in that set. Then $`A`$ is downward closed. Indeed, if $`y\,R\,x`$ and a counterexample set contains $`y`$, adjoining $`x`$ still gives a counterexample. On $`A`$, the relation $`R`$ is well-founded by definition.
2. Restrict to terms whose immediate subterms all lie in $`A`$. Suppose a nonempty set of words has no minimal element. Among the nonempty words minimize the numerical datum and then the annotation. Keep only words with this first letter. Removing it gives a set of tails that still has no minimal element. Use comprehension to collect all diagrams admitting such a counterexample. Choose a minimal diagram by [§1](01-def.md). Repeating the operation gives a descent to another such diagram, a contradiction. Minimizing the layer count first gives a minimal argument as well.
3. If any number lies outside $`A`$, the least such number in natural order has all its immediate subterms in $`A`$. Among the numbers outside $`A`$ satisfying this restriction, choose $`y`$ with minimal argument. In this comparison too, nonterms come first in natural order.
4. Among numbers satisfying $`x\,R\,y`$ and $`x\notin A`$, choose the numerically least $`x`$. The second clause of the comparison would contradict downward closure of $`A`$. In the first clause, all immediate subterms of $`x`$ precede $`y`$ and their codes are smaller than $`x`$, so they lie in $`A`$. Thus $`x`$ itself contradicts the choice of $`y`$. For nonterms the same contradiction follows from their natural order.

This proves the minimum principle in every model. By completeness of two-sorted first-order logic, `Tables.proof` gives a Hilbert proof. `FR.covered` embeds each fragment into the resulting presentation. Combining this with [§4](01-def.md) gives

```math
\begin{aligned}
\psi(J_h) &\lt \mathrm{otp}(\mathrm{OT}_h) \le \lvert Z_2\rvert, \cr
\psi(J_\omega) &= \sup_{h\lt\omega}\mathrm{otp}(\mathrm{OT}_h)
\le \lvert Z_2\rvert.
\end{aligned}
```

## Lean formalization

The following files cover the definitions in [Sections 1–4](01-def.md) and the proof of the upper bound.

| File | What Lean verifies |
| --- | --- |
| [Collapse.lean](../Collapse.lean) | Definition of $`\psi`$ for well-orders with finite support bounds and countability conditions, closure, minimality, comparison, injectivity, absence of gaps, the root limit, word minimization (`kb_min`) and induction for terms (`terms_wf`) |
| [FiniteReflection.lean](../FiniteReflection.lean) | Certificates and descent (`step_iff`), well-foundedness of $`F(\Omega)`$ (`head_wf`), the collapse `psiFR`, the root limit `limit` and the lower bound `FR.lower` in [§6](03-lower.md) |
| [Terms.lean](../Terms.lean) | Finite terms $`\mathrm{OT}_h`$ and uniqueness of values, the bounds `root_lt_type` and `type_le_next` of §4, the supremum `sup_types` and the reduction to embeddings `upper_of_covered` |
| [Compare.lean](../Compare.lean) | Comparison of finite terms by `before` and agreement with ordinal comparison on legal terms (`before_iff`) |
| [Internal.lean](../Internal.lean) | Transfer of the internal minimum principle from diagrams to words and terms via `words`, `terms` and `minimum` |
| [Arithmetic.lean](../Arithmetic.lean) | Arithmetic definitions of numerical functions and conditions, with their interpretation in each model |
| [Guard.lean](../Guard.lean) | Minimum principle for guarded comparison (`guarded_minimum`), Hilbert proof (`Tables.proof`) and construction of a `Presentation` |
| [Primitive.lean](../Primitive.lean) | Primitive recursive tables and their translation into arithmetic formulas |
| [Checker.lean](../Checker.lean) | Numerical checks for all 11 rules, equivalence to the certificate predicate (`verify_iff`) and primitive recursiveness (`verifyPR`) |
| [Codes.lean](../Codes.lean) | Term coding, both directions of validity (`names_active` and `active_names`) and correctness of comparison (`lt_iff`) |
| [Recursive.lean](../Recursive.lean) | Primitive recursiveness of validity and comparison on codes via `activePR`, `ltPR` and `lexPR` |
| [Upper.lean](../Upper.lean) | Fragment embeddings (`FR.covered`), the upper bound (`FR.upper`) and the main theorem (`FR.equality`) |

The rule numbers in the [appendix](01-def.md#encoding-proofs-of-descent) correspond to the line types in [FiniteReflection.lean](../FiniteReflection.lean#L42-L68) as follows.

| Number | Role | Line types |
| --- | --- | --- |
| 0–2 | Read off initial assumptions | `order`, `bounded`, `ancestor` |
| 3–4 | Apply transitivity or infer order from an edge | `trans`, `forget` |
| 5 | Check the common premise $`P`$ for finite reflection | `prepare` |
| 6–10 | Derive the position and edges of the copy | `prefixOrder`, `imageBound`, `prefixRow`, `inside`, `boundary` |

The rule `inside` handles preservation of both order and edges within the copy. The rules and the definition of descent follow `Rule` and `Accepted` in [CertificateSyntax.lean](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateSyntax.lean).

The [well-foundedness argument in §1](01-def.md#why-descent-is-well-founded) uses [CertificateRank.initial](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateRank.lean#L26) for the common bound and [CertificateTraceSound.transfer](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateTraceSound.lean#L50) to lower the bound. [Reflection.internalMinimum](../Reflection.lean) proves that a minimal element exists inside the model.

Recursiveness here is proved using Lean’s `PrimrecRel` and `ComputablePred`. You can run `before` in `Compare.lean` directly. The certificate and validity checks are defined as propositions. The project does not include a standalone checker.

## Related constructions

- [Por.reflect in bms-wo-sigma-1](https://github.com/koteitan/bms-wo-sigma-1/blob/a5fd68e4825e7134bd5624f930d8243574a73b79/Por/Reflection.lean) reflects internal edges and predicates at the upper endpoint of lower layers as a single finite diagram. Section 1 uses the positive information in it. For repetitions in $`Y`$, reflect the distinct points in increasing order and restore the original indexing. Provability at fixed $`h`$ uses the finite-layer interpretation from `z2_eq_bm4`. We do not assume that the two relations have the same extension.
- The collapse condition is of Bachmann–Howard type, as in [Freund, Π¹₁-Comprehension as a Well-Ordering Principle, Definition 1.2 and Proposition 2.6](https://arxiv.org/pdf/1809.06759). Here the inputs are descending sequences with finite reflection certificates. Each nonblank letter contributes its annotation to the support.
- The idea of fixing finite stages externally and taking their supremum draws on [Theorem 1.4 of Arai’s paper](https://arxiv.org/pdf/2311.12459#page=2) and the [correspondence table in oa-of-pi-n-collection-lean](https://github.com/koteitan/oa-of-pi-n-collection-lean/blob/04b889b95cc7d6f319b3175add67936b1acb0b2e/notes/00-paper-map.md). Arai includes dependent choice in $`Z_2`$ there. We use [Item1SchemaChallenge.Z2](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/SchemaChallenge.lean) throughout. We claim neither a correspondence between $`J_h`$ and Arai’s $`I_N`$ nor stagewise agreement of the two $`\psi`$ functions.

---

[Overview](../README.md) | [Definitions and the collapsing function](01-def.md) | [Lower bound](03-lower.md)
