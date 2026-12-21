[← Back](README.md)

# Sources of definitions and third-party Lean code

The proof uses Adam P. Goucher’s [The proof-theoretic ordinal of Z₂ and the Bashicu matrix system][goucher].
[Reflection.lean](Reflection.lean#L1) imports `Z2BM4.Equality` through the local dependency in [lakefile.toml](lakefile.toml).
The links below identify the revision used for the proof, `fd800eccc0d345f9d23dddbe86781d92c0de86b0`.
Lake resolves the sibling directory at build time.

## Definitions used in the proof

| Object | Source and convention | Use in this repository |
| --- | --- | --- |
| Second-order arithmetic | [`Item1SchemaChallenge.Z2` and `fullModel`][z2] use number and set sorts, induction and full comprehension. The axiom list has no separate dependent choice scheme. | [Internal.lean](Internal.lean) reasons in models of this theory. [Arithmetic.lean](Arithmetic.lean) uses the full model for the standard interpretation. |
| Proof-theoretic ordinal | [`Z2BM4.Presentation` and `z2Ordinal`][comparison] take the supremum of order types of recursive linear orders on the natural numbers with an arithmetic comparison formula and a Hilbert derivation of its minimum principle in Z₂. | [Guard.lean](Guard.lean#L171) constructs a presentation for each finite fragment. [Upper.lean](Upper.lean#L362) proves the equality for this specific supremum. |
| BM4 | [`parent`, `isAncestor`, `expand` and `seed`][reference] implement the array operations. [`Generated` and `Step`][generation] use all seeds and all natural expansion indices. Expansion trims trailing zero rows. A strict step changes the array. | The lower bound uses [`GeneratedArray` and `GeneratedStrictDescent`][order], the latter being the nonempty transitive closure of strict steps. [`bm4Ordinal` and `z2_eq_bm4`][equality] supply the order type and its equality with `z2Ordinal`. |
| Finite diagrams | [`CertificateRank.Forward`][rank] restricts marked edges to increasing column indices. [`CertificateSyntax.Mark`][syntax] reads the edge table using [`DiagramColumns.pair`][pair] and [`DiagramFormula.EntryValue`][beta]. | [`Reflection.Diagram`](Reflection.lean#L10) retains both the width and the numerical edge code. Distinct codes remain distinct even when they mark the same edges. |
| Finite reflection and descent | [`ReflectionChoice.Request`][request] specifies a block to copy. [`ValidRequest`, `Rule`, `Trace`, `Conclusion` and `Accepted`][syntax] specify the premises, the eleven rules and the certificate for a smaller bound. | [`Reflection.Step y x`](Reflection.lean#L15) means that a certificate from `x` to `y` is accepted in the full model. [`FR.step_iff`](FiniteReflection.lean#L104) relates it to the explicit witnesses in `FR.Check`. |
| Ordinal collapse | Anton Freund, [*Π¹₁-Comprehension as a Well-Ordering Principle*][freund], *Advances in Mathematics* **355** (2019), 106767. See [Definition 1.2][bh], [the least-closure construction on pp. 6–7][closure] and [Proposition 2.6][prop]. | [`Collapse.Data.psi`](Collapse.lean#L20) takes the least countable bound closed under earlier values whose supports fit below it. [`FR.psiFR`](FiniteReflection.lean#L343) applies this construction to the ordered, annotated paths `FR.Head`. The support consists of the ordinal annotations. |

The finite reflection idea comes from koteitan’s [`Por.reflect`][por]. It reflects a finite configuration together with its lower-level endpoint predicates. The proof here uses the positive information encoded by Goucher’s rules. It does not assume that the two reflection relations coincide.

DH, 「Bashicu Matrix System ver. 4 の停止性と展開関係の整礎性」, 巨大数研究 Wiki (2026). [Paper PDF][dh-paper], [announcement][dh-blog]. [bms-wo-sigma-1][bms-wo] uses DH’s definition of stable labels (Definition 18.1) and descent under expansion (Proposition 19.1).

The BM4 conventions follow Rachel Hunter, [*Well-Orderedness of the Bashicu Matrix System*, Definition 1.1 and Theorem 2.7][hunter] (2023, revised 2024). BashicuHyudora introduced [the matrix system][bashicu]. Koteitan’s [バシク行列の数式的定義][koteitan] describes the parent operation used to explain the ancestry marks. The proof uses the generated order above, without a large-number activation function.

Toshiyasu Arai, [*An ordinal analysis of Π<sub>N</sub>-Collection*, Theorem 1.4][arai] (2025, v4), inspired the supremum over finite levels. See also [the Lean project’s paper map][map]. Arai includes dependent choice in Z₂. The equality here uses Goucher’s definition above and does not identify the individual collapse values with Arai’s.

## Lean source adapted here

### Adam P. Goucher, z2_eq_bm4

Copyright © 2026 Adam P. Goucher. This attribution is based on the [source commit][author]. The source files below do not contain a separate copyright header.

- [Arithmetic.lean, lines 270–307](Arithmetic.lean#L270-L307) adapts [CertifiedPresentationResult.lean, lines 13–49][arith]. The block includes `NumOnly`, `noSetVar`, `noSetTerm`, `numericalArithmetic` and `arithmetic`. The local version qualifies `FirstOrder.Term` and generalizes the last theorem from the fixed-height matrix formula to every binary formula in `FR.Arith.Bin`.
- [FiniteReflection.lean, lines 33–83](FiniteReflection.lean#L33-L83) specializes the [eleven constructors of `CertificateSyntax.Rule`][rules] to the full model. `FR.Certificate.Line` records a numerical tag and the witnesses for each rule. [Checker.lean](Checker.lean) verifies the resulting annotations.

At the cited revision, the repository provides no top-level license or separate license for `Z2BM4/Converse`. The Apache license and notices below cover the separately identified foundation code. The terms for redistributing the adapted `Converse` material remain unconfirmed.

### koteitan, bms-wo-sigma-1

Copyright © 2026 koteitan. [CC BY-SA 4.0][cc].

The short ordinal arguments in [`succSmall`](Collapse.lean#L23-L27) and the countability step of [`sparse`](FiniteReflection.lean#L322-L327) follow [`Por.Omega1`][omega], specifically `om_succ_lt` and `countable_Iio`. Here the hypotheses are carried by the subtype `SmallOrd`. The source credits [bms-elem-pattern, `lean/Pattern/Chain.lean`][chain] via [1y-wo-por, `Por/Omega1.lean`][oneY].

## Imported proofs and notices

- **Diagram descent.** [Reflection.lean](Reflection.lean) uses [`CertificateRank.initial` and `rankGraph`][rank], [`CertificateTraceSound.transfer`][transfer] and [`DiagramRanking.minimum`][minimum]. For the lower bound, [`ancestryMask`][mask] encodes each matrix and [`expansionAccepted`][accepted] certifies each strict expansion.
- **Upper bound.** [Arithmetic.lean](Arithmetic.lean) uses [`canonical`][canonical] for least outputs and [`Raw.checker`][raw] for descent in a model. [Internal.lean](Internal.lean) uses [`NativeCompleteness.derive`][derive] to obtain a Hilbert derivation.
- **Mathlib.** The [Mathlib revision][mathlib] in [lake-manifest.json](lake-manifest.json) supplies ordinals, well-founded ranks, lexicographic orders, pairing and primitive recursion. Mathlib is an imported dependency under its [Apache License 2.0][mathlicense]. Its source files credit their respective authors.

### BMS-Well-Ordering-Lean and YesMetaZFC

The [foundation directory][foundation] of `z2_eq_bm4` contains the upstream BM4 and logic code. This project imports it through Lake. The following copyright notices are reproduced from its [NOTICE][notice]. See its [Apache License 2.0][license] and the linked notice for the full provenance and modification history.

> BMS-Well-Ordering-Lean
>
> Copyright 2026 EgoFakeFantasy and the BMS-Well-Ordering-Lean contributors.

[Upstream BMS-Well-Ordering-Lean revision][bmslean]

> YesMetaZFC
>
> Copyright 2026 lanxinge and the YesMetaZFC contributors.

[YesMetaZFC source baseline][yes] · [Upstream publication of the license and notice][yesnotice]

[goucher]: https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0
[z2]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/SchemaChallenge.lean#L70-L97
[comparison]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Comparison.lean#L16-L52
[reference]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation/BMS/Reference.lean#L194-L272
[generation]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation/BMS/Generation.lean#L14-L40
[order]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation/BMS/WellFoundedness.lean#L24-L33
[equality]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Equality.lean#L41-L47
[rank]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateRank.lean#L16-L50
[syntax]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateSyntax.lean#L11-L70
[pair]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/DiagramColumns.lean#L21
[beta]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/DiagramFormula.lean#L177
[request]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/ReflectionChoice.lean#L15-L22
[freund]: https://doi.org/10.1016/j.aim.2019.106767
[bh]: https://arxiv.org/pdf/1809.06759v3#page=2
[closure]: https://arxiv.org/pdf/1809.06759v3#page=6
[prop]: https://arxiv.org/pdf/1809.06759v3#page=9
[dh-paper]: https://googology.fandom.com/ja/wiki/%E3%83%95%E3%82%A1%E3%82%A4%E3%83%AB%3ABM4%28%E4%BD%9C%E6%88%90%E8%80%85%E6%83%85%E5%A0%B1%E4%BB%98%E3%81%8D%29.pdf
[dh-blog]: https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0%3ADeltaEta22223/BM4%E3%81%AE%E5%81%9C%E6%AD%A2%E6%80%A7%E8%A8%BC%E6%98%8E
[bms-wo]: https://github.com/koteitan/bms-wo-sigma-1/tree/a5fd68e4825e7134bd5624f930d8243574a73b79
[por]: https://github.com/koteitan/bms-wo-sigma-1/blob/a5fd68e4825e7134bd5624f930d8243574a73b79/Por/Reflection.lean#L47
[hunter]: https://arxiv.org/pdf/2307.04606v3
[bashicu]: https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0%3ABashicuHyudora/BASIC%E8%A8%80%E8%AA%9E%E3%81%AB%E3%82%88%E3%82%8B%E5%B7%A8%E5%A4%A7%E6%95%B0%E3%81%AE%E3%81%BE%E3%81%A8%E3%82%81#%E3%83%90%E3%82%B7%E3%82%AF%E8%A1%8C%E5%88%97%E6%95%B0%28Bashicu_matrix_number%29
[koteitan]: https://googology.fandom.com/ja/wiki/ユーザーブログ:Koteitan/バシク行列の数式的定義
[arai]: https://arxiv.org/pdf/2311.12459v4#page=2
[map]: https://github.com/koteitan/oa-of-pi-n-collection-lean/blob/04b889b95cc7d6f319b3175add67936b1acb0b2e/notes/00-paper-map.md
[author]: https://github.com/apgoucher/z2_eq_bm4/commit/0af5e5855d6f98185be0655c2550e567b3e90944
[arith]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertifiedPresentationResult.lean#L13-L49
[rules]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateSyntax.lean#L40-L57
[cc]: https://github.com/koteitan/bms-wo-sigma-1/blob/a5fd68e4825e7134bd5624f930d8243574a73b79/LICENSE
[omega]: https://github.com/koteitan/bms-wo-sigma-1/blob/a5fd68e4825e7134bd5624f930d8243574a73b79/Por/Omega1.lean#L25-L34
[chain]: https://github.com/koteitan/bms-elem-pattern/blob/201f695c48021c2e2e4776292ed228859d8ef317/lean/Pattern/Chain.lean
[oneY]: https://github.com/koteitan/1y-wo-por/blob/bc30234b315da5d9a0bf4e97164d50953b4de0d4/Por/Omega1.lean
[transfer]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateTraceSound.lean#L50
[minimum]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/DiagramRanking.lean#L30
[mask]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/StandardCertificateDiagram.lean#L26
[accepted]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/StandardCertificate.lean#L232
[canonical]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertifiedPresentationGuard.lean#L18
[raw]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertifiedPresentationRaw.lean#L170
[derive]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/NativeCompleteness.lean#L17
[mathlib]: https://github.com/leanprover-community/mathlib4/tree/eba3d887fc52c98627f4b81507c0efc3096e91b9
[mathlicense]: https://github.com/leanprover-community/mathlib4/blob/eba3d887fc52c98627f4b81507c0efc3096e91b9/LICENSE
[foundation]: https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation
[notice]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation/NOTICE
[license]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation/LICENSE
[bmslean]: https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean/tree/3a4a945fd8dfc32e608189aa1d70d7e42912d353
[yes]: https://github.com/lanxinge/YesMetaZFC/tree/b36e2434459fa71bd6d5ff91f0882058a9746399
[yesnotice]: https://github.com/lanxinge/YesMetaZFC/commit/e96f71ce8ded154d930edec85136172281c5aa57
