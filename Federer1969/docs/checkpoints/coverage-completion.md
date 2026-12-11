# Coverage completion

## Scope

The user requests completion of the proof and coverage gaps identified
after the Chapter 3 release, in Federer's stated generality. Preserve
explicit omissions: 1.1.3, the excluded examples of 2.8.8–9, the deferred
material of 2.10.46, Kneser’s second paragraph of 3.2.40, and the Ward
construction cited in 2.10.27. Historical questions and commentary do not
become theorem obligations.

The baseline full-project validation is recorded in
[the full-project report](chapter3-full-validation.json).
No new proof is certified by that earlier validation.

## Method

Read Federer's actual passage, preceding pages, earlier enumerated
conclusions, and earlier subsection items before devising a proof.
Identify the intended dependencies and reuse their existing formal
statements. Check hypotheses, scalar fields, conventions, endpoints and
opaque interfaces. Prove only missing connections or extensions.
Preserve checked counterexamples to false printed assertions; do not
claim a proof of a refuted statement.

Run validation stages in sequence and preserve source inputs
during each stage.

## Completion queue

| Item | Assertion | Status |
| --- | --- | --- |
| 1.4.4 | General corrected coefficient noninjectivity | Complete; [supplement validation](1.4.4-supplement-validation.json) passed |
| 1.4.5 | Sharp exceptional-case classification for the ordinary tensor product | Complete; [supplement validation](1.4.5-supplement-validation.json) passed |
| 2.10.11 | Real-dimensional Hausdorff bound and spherical variant | Complete with a proved correction of the false spherical parenthesis; [supplement validation](2.10.11-supplement-validation.json) passed |
| 2.10.17(3) | Original partial-quotient assertion | Complete; [supplement validation](2.10.17-supplement-validation.json) passed |
| 2.10.19 | Five real-dimensional density estimates | Complete; [supplement validation](2.10.19-supplement-validation.json) passed |
| 2.10.24 | Real-dimensional Hausdorff and spherical applications | Complete; [supplement validation](2.10.24-supplement-validation.json) passed |
| 2.10.25 | Real-dimensional fibre bound | Complete; [supplement validation](2.10.25-supplement-validation.json) passed |
| 2.10.26 | Real-dimensional fibre measurability | Complete; [supplement validation](2.10.26-supplement-validation.json) passed |
| 2.10.27 | Real-dimensional section/product inequalities and cited nonreplacement assertion | All three original real-degree inequalities registered and validated; [spherical supplement](2.10.27-supplement-validation.json). The user intentionally omitted the cited Ward construction |
| 2.10.28 | Standard Hausdorff identification of the power-gauge application | Complete; [supplement validation](2.10.28-supplement-validation.json) passed |
| 2.10.29 | Actual Gamma-normalized Hausdorff conclusions | Complete; [supplement validation](2.10.29-supplement-validation.json) passed |
| 2.10.42 | Real-dimensional spherical/Hausdorff comparison | Complete; [supplement validation](2.10.42-supplement-validation.json) passed |
| 2.10.45 | Real-dimensional Euclidean-factor product theorem | Complete; [supplement validation](2.10.45-supplement-validation.json) passed |
| 3.2.45 | Full mixed-volume comparisons, exponent continuity and Gillespie products | Complete original continuity, sharp comparisons, full bounded-convex ordinary section integral, all-set Gillespie section upper integral and measurable-first-factor product equality; [section/product validation](3.2.45-sections-supplement-validation.json). The false printed quantitative estimate retains its proved correction |
| 2.10.6 | Assemble the nonexcluded comparison assertions using the completed dependencies | Complete original diagram, coefficient bounds, bounded and unbounded ratios, original examples and ambient/rectifiable agreements; [supplement validation](2.10.6-supplement-validation.json) passed |
| 3.4.8(5), proof | Stronger sigma-compactness assertion for the original reduction sets | Original real assertion complete for arbitrary proper ideals; [supplement validation](3.4.8-auxiliary-supplement-validation.json) passed |

The order follows mathematical dependencies. The stronger original real
auxiliary claim in 3.4.8(5) now has the validated supplement linked above.
Its independent numbered Borel proof remains available. Historical reuse
plans below retain their original scope. Every completion record
must state the actual new validation and preserve earlier assumption sets.

## Ward citation: intentional omission

All nonomitted entries in the completion queue have passed their recorded
registered checks. The user stopped Ward development and explicitly marked
the cited construction intentionally omitted.

Federer gives no Ward construction in 2.10.27. On printed p. 190, he cites
[Ward1964](../bibliography.md#ward1964) for the parenthetical failure of
replacing both spherical measures by Hausdorff measures. The three original
inequalities are proved. The explicit Cantor-product constructions of
2.10.29, pp. 193–195, are also proved.

The compact limit and its arbitrary-cover
section-length bound remain unproved. The drafts do not certify the cited
counterexample. Further Ward development requires an explicit request. No registered proof changed when this omission was recorded.

## Reuse notes

The following notes preserve the reuse review made before the supplements.
Their proposed connections are superseded by the completed proofs above.

For 2.10.17(3), check the preceding construction before changing the
quotient: the uncut covering measure of a generator is bounded by its
cost. Thus a zero-cost generator has zero uncut mass, also after
intersection with A. This suggests transferring the original upper
bound to the existing modified-quotient theorem. This is a source-review
plan from before the completed 2.10.17 supplement.

The sharp 1.4.5 classification reuses grading, the exterior dimension law,
independent duals and the existing commutator witnesses. Four concrete
boundary regressions pass. The released 2.10.17 supplement preserves the original partial quotient
and uses the zero-cost generator bound from 2.10.1.

For the reverse inequalities mentioned in 2.10.27, reuse the now
canonical 2.10.29 Cantor examples and their original positive powers.
The Gamma normalizer at the target degree is independent of its factor
degree. The concrete half-degree product already checks the zero and
one target degrees.

For 2.10.19(3)-(5), the sealed degree-one spherical enlargement now
satisfies the real-power weak growth laws through its public geometric
interface. All five real-degree estimates passed registered checks.
The same transfer and existing real-power compact cutoff laws are the
first reuse route for the real-degree applications of 2.10.24.
