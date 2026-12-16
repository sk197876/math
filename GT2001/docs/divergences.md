# Divergences from Gilbarg and Trudinger (2001)

The entries below concern the material added for Kolasiński (2026),
Theorem 4.7. Each entry names the printed item, the Rocq declarations and
the difference.

## Lemma 7.2 for p = 1, p. 148

Files: `MollificationLoneContraction.v`, `MollificationLoneRegularisation.v`,
`MollificationLoneLocal.v`.

The printed proof derives (7.15) from Hölder's inequality. For p = 1 the
pointwise bound |u_h(x)| ≤ ∫ ρ(z) |u(x − hz)| dz is the triangle
inequality for the integral, and the Fubini identity already used for
(7.15) gives the contraction `gt_7_15_euclidean_convolution_lone`. The
local statement `gt_7_2_mollification_lone_local` extends u by zero
outside a compact neighbourhood of the given compact set, as at the end of
the printed proof. The sequential form `gt_7_2_mollification_lone_sequence`
and the corollary `gt_7_2_lone_regularisations_vanish` (regularisations
vanishing on compact sets force u = 0 almost everywhere) are not stated
in the book; they are used in Kolasiński (2026), 3.6, and in the proof of
Lemma 7.5.

## Lemma 7.3 and (7.17), p. 150

File: `MollificationCompactInterior.v`.

The regularisation is taken of the truncation of u to an arbitrary compact
set C ⊆ Ω, so that it is smooth on all of R^n; (7.17) is asserted at the
points y whose closed ball of radius h lies in C. The book regularises u
itself on {x : dist(x, ∂Ω) > h}.

## Lemma 7.5, pp. 151–152

Files: `SobolevChainRuleTools.v`, `SobolevChainRuleLimits.v`,
`SobolevChainRule.v`.

- The statement is made for one direction i: D_i u = w implies
  D_i f(u) = f'(u) w. The book's u ∈ W^1(Ω) is the conjunction over i.
- The hypotheses f ∈ C^1(R) and f' ∈ L^∞(R) are formalised by
  `is_norm_class_one_field` on R together with |f'(t)| ≤ M for all t;
  f'(t) is written `Df t 1`.
- The proof is carried out for f : R^k → R of class 1 with bounded partial
  derivatives |Df(y)(e_j)| ≤ M and for u whose coordinates have the weak
  derivatives D_i u_j = W_j (`gt_7_5_chain_rule_coordinates`,
  `gt_7_5_vector_chain_rule`). This generalisation is asserted in
  Kolasiński (2026), 3.6 and 4.7, with the remark that the printed proof
  applies; Lemma 7.5 itself is the case k = 1 (`gt_7_5_chain_rule`).
- The approximating sequence u_m of the printed proof (from Theorem 7.4)
  is chosen anew for every test: u_m is the regularisation of the
  truncation of u to a compact neighbourhood of the support of the test,
  with radii tending to zero (Lemmas 7.2 and 7.3). The a.e. convergent
  subsequence and the dominated convergence theorem are used as printed.
- The W^{1,p} statements `gt_7_5_vector_chain_rule_lp` (f(0) = 0) and
  `gt_7_5_vector_chain_rule_lp_bounded` (f bounded, Ω of finite measure)
  correspond to the remark of §7.5, p. 154, that W^1 may be replaced by
  W^{1,p}. The book states no hypothesis there; without f(0) = 0 or
  finiteness of the measure of Ω the composite need not lie in L^p.

## Lemma 7.6 and (7.20), p. 152

Files: `SobolevPositivePartFunctions.v`, `SobolevWeakDominatedLimit.v`,
`SobolevPositivePart.v`.

- The book approximates u^+ by f_ε(u) with f_ε(t) = (t² + ε²)^{1/2} − ε
  for t > 0 and f_ε(t) = 0 for t ≤ 0. The formalisation uses
  f_m(t) = F((m + 1)t)/(m + 1), where F(s) = 0 for s ≤ 0,
  F(s) = s²/2 for 0 ≤ s ≤ 1 and F(s) = s − 1/2 for s ≥ 1
  (`gt_7_6_positive_approximation`). The derivative of F is Lipschitz,
  so that the class 1 property follows from a Taylor estimate
  (`gt_7_6_scalar_class_one`), and |f_m(t) − t^+| ≤ 1/(m + 1).
- The passage to the limit ε → 0 is the general statement
  `gt_7_6_weak_derivative_dominated_limit`: pointwise convergence of the
  functions and of their weak derivatives, with errors dominated by
  locally integrable functions, preserves (7.16).
- As in the book, u^- = −(−u)^+ and |u| = u^+ − u^-. The weak
  derivative of the affine image cu + d (`gt_7_6_weak_derivative_affine`)
  is obtained from Lemma 7.5.

## Lemma 7.7, p. 152

File: `SobolevPositivePart.v`.

The statement `gt_7_7_derivative_zero_level` is made for one direction
and one level c: almost every x ∈ Ω with u(x) = c satisfies w(x) = 0,
with respect to the Lebesgue measure restricted to Ω. The constant is
reduced to zero by Lemma 7.5 applied to t ↦ t − c; the uniqueness of the
weak derivative is `gt_7_3_weak_density_difference_test` with
`gt_7_3_zero_test_density`.

## Lemma 7.16 and (7.41), pp. 162–163

[PotentialMeanSubsetFubini.v](../theories/PotentialMeanSubsetFubini.v)
averages the signed segment identity over a measurable subset of the
convex domain. The book averages over the whole domain. The subset form
uses the restricted Lebesgue measure and the same order of integration
as the book. Menne (2012), Lemma 6.1, uses this step with its averaging set.
[PotentialMeanSubsetEstimate.v](../theories/PotentialMeanSubsetEstimate.v)
integrates the signed segment derivative over the averaging subset and
the time envelope over the containing convex domain. It uses any positive
upper bound for distances from the pole to the domain. The measurable
subset form uses a Borel subset with the same restricted Lebesgue measure.
These estimates are for scalar fields of class one on the whole space
with a bounded gradient majorant on the domain.

## (7.45), p. 164: vanishing gradient on a ball

File: `PoincareBallZeroGradient.v`.

`gt_7_45_ball_zero_gradient_constant` is not stated in the book. It is
proved for u ∈ W^{1,2}(B), the exponent for which (7.45) with p = 1 is
available on the whole ball (`gt_7_45_weak_ball_mean_poincare_lone`), and
for weak partial derivatives w_j vanishing almost everywhere. The
constant is the mean of u over B.

## Vector-valued W^{1,p}_0

File: `SobolevVectorMaps.v`.

`is_vector_zero_trace_sobolev_map` requires every coordinate function to
lie in W^{1,p}_0(Ω), §7.5, p. 154, in addition to
`is_vector_sobolev_map`.

## §7.5, p. 154: compact support implies zero trace

File: `SobolevCompactZeroTrace.v`.

The book states the remark for W^{1,p}_loc(Ω) and derives it from
Theorem 7.4. `gt_7_5_compact_support_zero_trace` is proved for
u ∈ W^{1,p}(Ω) with 1 < p on a domain of finite measure, the setting of
`gt_7_22_zero_trace_from_coordinate_approximations` and of the
convergence result `gt_7_6_mollification_partial_converges`. The
support condition is pointwise: u(x) = 0 for x ∈ Ω outside a compact
set K ⊂ Ω. The approximating tests are the regularisations u_h of
(7.13) for small h, realised as tests by Federer 4.1.1; their
convergence on a neighbourhood of K is Lemma 7.2 with (7.17). Outside
that neighbourhood the weak derivatives vanish almost everywhere by
Lemma 7.7 (`gt_7_7_derivative_zero_level` with c = 0). The
regularisation with the support property is
`gt_7_3_compact_mollification_support` in
`MollificationCompactSupport.v`, whose construction repeats that of
`gt_7_3_compact_mollification`; the earlier module is unchanged.

## (7.18), pp. 150–151: products with a smooth cutoff

File: `SobolevCutoffProduct.v`.

The cutoff ζ is a function smooth on Ω, vanishing outside a compact set
K ⊂ Ω, with a class-one field Dζ on Ω. It is realised as a test of D(Ω)
(`gt_7_5_cutoff_test`); the test equals ζ on R^n, since both vanish
outside Ω. The bounds and the measurability required by
`gt_7_18_weak_smooth_coefficient_product` are those of tests
(`gt_7_24_test_bounded_measurable`), and its derivative is changed
outside Ω, a null set for the measure on Ω, to the stated one. In the
vector statements any map equal on Ω to ζ Du + Dζ·u is a weak
differential; `gt_7_5_cutoff_product_differential` is the explicit map
ζ Du + hom_comp (scalar_coefficient_linear_map u) Dζ.

## (7.16) and (7.18): zero extension of a product with a cutoff

File: `SobolevCutoffZeroExtension.v`.

The book uses this extension without a separate statement. For a test
φ of D(R^n), (7.16) on R^n is reduced to (7.16) for u on Ω with the
tests φζ and φ D_jζ of D(Ω) (`gt_7_18_smooth_coefficient_test_product`).
The function ζu itself vanishes outside Ω and needs no truncation; the
derivative is truncated by `total_scalar_cutoff`. The interior
hypothesis for R^n is a parameter `hT`, so that the result applies with
any proof of `forall x, setT x -> norm_domain_interior NX setT x`.
