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

The map $`E`$ is injective. The codes of legal terms are precisely the numbers satisfying `Codes.Active h`. We compute term comparison, word comparison and the test that every annotation in a word is below a given term by joint recursion. Each call decreases the sum of the two input codes, so we can look up earlier entries in a table ordered by this sum. Validity and comparison, including the certificate check in [§1](01-def.md), are primitive recursive.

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
\psi(J_h) &\lt \operatorname{otp}(\mathrm{OT}_h) \le \lvert Z_2\rvert, \cr
\psi(J_\omega) &= \sup_{h\lt\omega}\operatorname{otp}(\mathrm{OT}_h)
\le \lvert Z_2\rvert.
\end{aligned}
```

## Lean formalization

| File | What Lean verifies |
| --- | --- |
| [Internal.lean](../Internal.lean) | Transfer of the internal minimum principle from diagrams to words and terms via `words`, `terms` and `minimum` |
| [Arithmetic.lean](../Arithmetic.lean) | Arithmetic definitions of numerical functions and conditions, with their interpretation in each model |
| [Guard.lean](../Guard.lean) | Minimum principle for guarded comparison (`guarded_minimum`), Hilbert proof (`Tables.proof`) and construction of a `Presentation` |
| [Primitive.lean](../Primitive.lean) | Primitive recursive tables and their translation into arithmetic formulas |
| [Checker.lean](../Checker.lean) | Numerical checks for all 11 rules, equivalence to the certificate predicate (`verify_iff`) and primitive recursiveness (`verifyPR`) |
| [Codes.lean](../Codes.lean) | Term coding, both directions of validity (`names_active` and `active_names`) and correctness of comparison (`lt_iff`) |
| [Recursive.lean](../Recursive.lean) | Primitive recursiveness of validity and comparison on codes via `activePR`, `ltPR` and `lexPR` |
| [Upper.lean](../Upper.lean) | Fragment embeddings (`FR.covered`), the upper bound (`FR.upper`) and the main theorem (`FR.equality`) |

Recursiveness here is proved using Lean’s `PrimrecRel` and `ComputablePred`. You can run `before` in `Compare.lean` directly. The certificate and validity checks are defined as propositions. The project does not include a standalone checker.

---

[Overview](../README.md) | [Definitions and the collapsing function](01-def.md) | [Lower bound](03-lower.md)
