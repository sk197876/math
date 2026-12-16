(** Kolasiński, Lemma 10.7. On the positive-integer density
    carrier, compare the tangents of the varifold weight,
    the Hausdorff measure and a retained rectifiable chart. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality functions reals ereal topology.
From Federer Require Import ModuleQuotient GrassmannSubspaces GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerNorm InnerMetric RealNormUP NormMetric Hom GrassmannDimensionInclusion
  MetricSubsetBackground MetricDensities MetricDensityMonotonicity HausdorffMeasure HausdorffClosedCoverAgreement
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction MeasurePushforward MeasureAlmostUP MeasureAlmostBasic MeasureAlmostOnCover
  TopologicalBorel BorelRegularMeasureUP MeasureAbsoluteContinuity
  MeasureApproximateTangentUP MeasureApproximateTangentCriterion CountablyMeasureRectifiableOperations
  RectifiableSetUP PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardVarifolds AllardRectifiableVarifolds
  AllardLocalVarifolds AllardLocalFirstVariation AllardCompactnessStatement AllardLocalVarifoldOpenRestriction
  AllardLocalWeightRegularity AllardLocalIntegralDensity.
From Santilli2019d Require Import ApproximateRectifiableChart ApproximateFirstModelFromTangent
  ApproximateSetDifferentiability.
From MK2 Require Import SupportDensityCarrier SupportDensityMeasure SupportDensityRectifiable.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayApproximateCarrierTangent.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation Y := (real_norm_metric_space hN).
Local Notation H := (@hausdorff_measure R X m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variables (U : set X) (V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R).
Local Notation mu := (local_varifold_weight V).
Local Notation A := (@mk2_support_density_carrier R n m U V).
Local Notation nu := (measure_restrict H A).
Local Notation tangent M a := (measure_approximate_tangent_cone hN M m a).
Local Notation carrier G := ([set v : X | grassmann_val G v]).

Lemma mk2_10_7_tangent_measure_comparison (f g : set X -> \bar R) a :
  is_measure f -> is_measure g -> (forall F, (f F <= g F)%E) -> tangent f a `<=` tangent g a.
Proof.
move=> mf mg order v hv.
apply: (@measure_approximate_tangent_directional_criterion R E N hN g m a v mg).2=> e e0.
pose F := @approximate_direction_cone R E N a v e.
have pos := (@measure_approximate_tangent_directional_criterion R E N hN f m a v mf).1 hv e e0.
have below : (upper_metric_density m (measure_restrict f F) (a:Y) <=
    upper_metric_density m (measure_restrict g F) (a:Y))%E.
  exact: (@metric_densities_monotone R Y m (measure_restrict f F) (measure_restrict g F)
    a (fun B => order (F `&` B))).2.
exact: lt_le_trans pos below.
Qed.

Theorem mk2_10_7_carrier_has_first_model (dim : (m <= n)%N) :
  (0 < m)%N -> open U -> is_local_integral_varifold V ->
  @allard_local_total_first_variation R n m U V U = 0%E ->
  measure_almost_everywhere mu [set a | A a /\ forall (T : projection_grassmann R n m),
    partial_function_graph (@approximate_tangent_plane R n m mu) a T ->
    tangent nu a = carrier (orthogonal_projector_image (projection_grassmannP T)) /\
    exists P, @santilli_3_8_candidate R n m T dim A a 1 0 P].
Proof.
move=> m0 open_U integral_V stationary_V.
have measure_H := @hausdorff_measure_is_measure R X m.
have measure_mu := allard_local_weight_is_measure integral_V.1.
have measure_nu := measure_restrict_is_measure measure_H A.
have [borel_A carried] := mk2_10_7_integral_density_carrier open_U integral_V.
have measured_A := @borel_regular_borel_measurable R X H measure_H
  (@hausdorff_measure_borel_regular R X m) A borel_A.
have [dominates absolutely_continuous] := mk2_10_7_integral_density_measure_comparison open_U integral_V.
have rect_A := @mk2_10_14_integral_density_carrier_rectifiable R n m U V open_U integral_V.
have [K [O [compact_K open_O _ exhaust]]] := @open_set_compact_exhaustion R n U open_U.
pose F j := A `&` K j.
have cover : A `<=` \bigcup_j F j.
  move=> a Aa; have [j _ aO] := exhaust a Aa.1.2.
  by exists j; split=> //; exact: (open_O j).2 a aO.
have charts j : measure_almost_everywhere_on H (F j) (@santilli_3_16_rectifiable_chart_at R m n A).
  have compact_j := (compact_K j).1.
  have finite := @mk2_10_14_integral_density_carrier_locally_finite R n m U V
    open_U integral_V stationary_V (K j) compact_j (compact_K j).2.
  have measured_K := @borel_regular_borel_measurable R X H measure_H
    (@hausdorff_measure_borel_regular R X m) _ (closed_borel_set (compact_closed (@metric_hausdorff R X) compact_j)).
  have measured := @measure_measurable_intersection R X H measure_H A (K j) measured_A measured_K.
  have rect : is_measure_m_rectifiable H m (F j).
    split; last exact finite.
    have sub_F : F j `<=` A by move=> x [Ax _].
    exact: (@countably_measure_rectifiable_subset R X H m A (F j) sub_F rect_A).
  have ae := @santilli_3_16_ae_rectifiable_chart R m n (F j) rect measured.
  apply: (measure_null_subset measure_H _ ae)=> a [Fa no_chart]; split; first exact Fa.
  move=> [E0 [P [sub_E [eq_tan lower]]]].
  apply: no_chart; exists E0,P; split; first by move=> x Ex; exact: (sub_E x Ex).1.
  split; first exact eq_tan.
  move=> v Pv e e0.
  have [d [c [d0 [c0 lower_j]]]] := lower v Pv e e0.
  exists d,c; split; first exact d0.
  split; first exact c0.
  move=> r near; apply: le_trans (lower_j r near) (measure_mono measure_H _).
  by move=> x [[y [Ay _] <-] close]; split; [exists y|].
have loss : H (A `\` \bigcup_j F j) = 0%E.
  apply: (measure_null_subset measure_H _ (measure_empty measure_H))=> a [Aa absent].
  exact: absent (cover a Aa).
have almost_chart := @measure_almost_on_countable_cover R X nat H A setT F
  (@santilli_3_16_rectifiable_chart_at R m n A) measure_H (countableP _) loss (fun j _ => charts j).
have chart_mu : measure_almost_everywhere mu (@santilli_3_16_rectifiable_chart_at R m n A).
  apply: absolutely_continuous.
  exact almost_chart.
have carries : measure_almost_everywhere mu A.
  have outside : mu (~` U) = 0%E.
    have [measure_V _] := integral_V.1.
    rewrite /local_varifold_weight /varifold_weight /allard_local_to_ambient /measure_pushforward.
    have empty : (set_val : @metric_subset R GB (pi @^-1` U) -> GB) @^-1` (pi @^-1` (~` U)) = set0.
      apply/seteqP; split=> [z outside_U|z []].
      exact: outside_U (set_valP z).
    by rewrite empty (measure_empty measure_V).
  have inclusion : (~` A) `<=` ((U `\` A) `|` (~` U)).
    move=> x absent.
    by case: (pselect (U x))=> in_U; [left; split|right].
  have mass := @measure_null_union R X mu measure_mu (U `\` A) (~` U) carried outside.
  exact (@measure_null_subset R X mu measure_mu _ _ inclusion mass).
apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_and measure_mu carries chart_mu)).
move=> a [Aa [E0 [P [sub_E [eq_tan directions]]]]].
split; first exact Aa.
move=> T T_mu.
pose G0 := orthogonal_projector_image (projection_grassmannP T).
have mu_plane : tangent mu a = carrier G0.
  rewrite ((@approximate_tangent_planeE R n m mu a T).1 T_mu).
  by apply/seteqP; split=> x; [exact: (orthogonal_projector_imageE (projection_grassmannP T) x).2|
    exact: (orthogonal_projector_imageE (projection_grassmannP T) x).1].
have dom_chart B : (measure_restrict H E0 B <= nu B)%E.
  apply: (@measure_mono R X H measure_H (E0 `&` B) (A `&` B)).
  by move=> x [Ex Bx]; split; first exact: sub_E x Ex.
have small := @mk2_10_7_tangent_measure_comparison (measure_restrict H E0) nu a
  (measure_restrict_is_measure measure_H E0) measure_nu dom_chart.
have large := @mk2_10_7_tangent_measure_comparison nu mu a measure_nu measure_mu dominates.
have include : forall v, grassmann_val P v -> grassmann_val G0 v.
  by move=> v Pv; have h : carrier G0 v by rewrite -mu_plane; apply: large; apply: small; rewrite eq_tan.
have equal := @grassmann_equal_dimension_inclusion R E m P G0 include.
have nu_plane : tangent nu a = carrier G0.
  apply/seteqP; split=> v.
  - by rewrite -mu_plane; exact: large v.
  by move=> Gv; apply: small; rewrite eq_tan; exact: (equal v).2 Gv.
split; first exact nu_plane.
eexists.
apply: (@santilli_3_16_first_model_of_tangent R n m T dim A a m0 nu_plane).
move=> v Gv e e0.
exact: directions v ((equal v).2 Gv) e e0.
Qed.

End DecayApproximateCarrierTangent.
