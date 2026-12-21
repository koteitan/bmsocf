[← Back](../README.md) | [Chinese (Simplified)](../zh-hans/03-lower.md) | [Chinese (Traditional)](../zh-hant/03-lower.md) | [English](../en/03-lower.md) | [Japanese](../ja/03-lower.md) | [Korean](../ko/03-lower.md)

# 6. Lower bound from BMS — $`\lvert Z_2\rvert \le \psi_{\mathrm{FR}}(J_\omega)`$

[Overview](../README.md) | [Definitions and the collapsing function](01-def.md) | [Upper bound](02-upper.md)

This is where BM4 expansion first enters. We allow every proper expansion at a natural number, independently of the activation function used to define large numbers. We compare order types using [GeneratedArray](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation/BMS/WellFoundedness.lean) with zero rows removed and the relation `GeneratedStrictDescent`.

For a matrix $`M`$ with at most $`h`$ rows, take its columns from left to right as the points of the diagram $`D_h(M)`$. The set $`A_k(D_h(M))`$ of initial edges in [§1](01-def.md#diagrams-and-initial-assumptions) consists of all pairs $`(i,j)`$ for which starting at column $`j`$ and following the parent in row $`k`$ one or more times leads to column $`i`$. We use Koteitan’s mathematical definition of Bashicu matrices for the parent relation. Rows and columns start at 0. Missing rows have no initial edges.

Expansion never increases the row count. For every proper expansion, [expansionAccepted](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/StandardCertificate.lean) supplies a proof of

```math
D_h(M[n]) \lt_h D_h(M)
```

The reflection used here is the simultaneous copy of [§1](01-def.md). Reflecting each column of the bad part separately would not guarantee preservation of edges between columns.

Put $`\rho_h(D) = \sup \{\rho_h(E)+1 \mid E \lt_h D\}`$. If the position of a generated matrix $`M`$ in BM4 is $`\mathrm{pos}(M)`$, then

```math
\mathrm{pos}(M) \le \rho_h(D_h(M)).
```

Indeed, every matrix below $`M`$ is obtained by finitely many proper expansions and therefore has strictly smaller diagram rank. The inequality follows by well-founded induction on $`M`$.

Fix a diagram $`D`$. For every legal word $`t`$ ending in this diagram with all annotations blank, we have $`\rho_h(D) \le \psi(t)`$. For each $`E \lt_h D`$ we can extend the word by attaching a proof. The extension precedes $`t`$ and has empty support, so its collapsed value is strictly smaller. This permits well-founded induction on $`D`$. In particular, the one-letter word for $`D`$ precedes the root. Denote the set of diagrams with $`h`$ layers by $`\mathcal D_h`$. We obtain

```math
\begin{aligned}
\lvert Z_2\rvert &= \mathrm{otp}(\mathrm{BM4}) \cr
&\le \sup_{h \lt \omega}\ \sup_{D \in \mathcal D_h} \bigl(\rho_h(D)+1\bigr) \cr
&\le \sup_{h \lt \omega} \psi(J_h) \cr
&= \psi(J_\omega).
\end{aligned}
```

Together with [§5](02-upper.md) this proves the main equality. The intermediate supremum of diagram ranks has the same value. This does not imply equality between the position of an individual matrix and the collapsed value of a particular word.

## Main theorem and consequences

By `FR.equality`, `FR.roots_eq`, `FR.height_eq` and `FR.sup_types`, the supremum $`\delta`$ of diagram ranks in §6 also occurs in the following chain of equalities.

```math
\begin{aligned}
\lvert Z_2\rvert &= \delta = \psi_{\mathrm{FR}}(J_\omega) \cr
&= \sup_{h \lt \omega} \psi_{\mathrm{FR}}(J_h) \cr
&= \sup_{h \lt \omega} \mathrm{otp}(\mathrm{OT}_h).
\end{aligned}
```

Moreover, `FR.fragment_lt` places every individual fragment strictly below $`\lvert Z_2\rvert`$. The output of `#print axioms FR.equality` contains only `propext`, `Classical.choice` and `Quot.sound`.

## Lean formalization

| File | What Lean verifies |
| --- | --- |
| [Reflection.lean](../Reflection.lean) | Well-foundedness of all standard diagrams (`step_wf`), minimality inside arbitrary models (`internalMinimum`), BM4 positions (`position_le`), the bound $`\mathrm{z2Ordinal} \le \mathrm{height}`$ (`lower`) and a sufficient condition for bounding ranks by word values (`pathBound`) |

---

[Overview](../README.md) | [Definitions and the collapsing function](01-def.md) | [Upper bound](02-upper.md)
