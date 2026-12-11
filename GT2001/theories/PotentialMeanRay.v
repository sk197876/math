(** Gilbarg and Trudinger (2001), Lemma 7.16, pp. 162–163.
    Integrate the classical derivative along the segment from x to y. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom InnerConvex GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP RealMetricBackground NormMetric
  NormDifferentialUP NormDifferentialAffineLine NormHigherCurveDerivativeUP
  NormClassOneUP NormClassOneDirectionalField NormClassZeroTopology
  NormedCurveFundamentalTheorem NormedStieltjesLaws NormedStieltjesLocal NormedStieltjesUnique
  StieltjesLebesgueInduced LebesgueContinuousDegenerateIntegral LocalUniquenessExample
  LebesgueScalarMeasure SegmentRetractionTopology StieltjesSubstitution ScalarNormExtendedEmbedding
  ExtendedRealOrderTopology PartialFunctionUP PartialZeroExtension
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralGraphEquivalence SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanRay.
Variable R : realType.
Local Notation NS := (fun s : R^o => `|s|).
Local Notation GS := (@scalar_absolute_value_norm R).

Lemma gt_scalar_segment_integral_on_domain (U : set R) (F D : R -> R) a b :
  a <= b ->
  (forall t, a <= t <= b -> U t) ->
  (forall t, U t -> has_norm_differential NS NS U F t
    (@scalar_coefficient_linear_map R R^o (D t))) ->
  norm_class_zero NS NS U D ->
  is_measure_subset_integral (@lebesgue_scalar_measure R) `[a,b]
    (real_total_integrand D) (F b-F a)%:E.
Proof.
move=> hab hU hD hC.
have hFTC := @normed_curve_fundamental_theorem R R^o NS GS U F D a b hab hU hD hC.
pose E t := D (segment_retraction a b t).
have hE : continuous (E : real_line_metric R -> real_line_metric R).
  move=> t.
  have ht := hU _ (@segment_retraction_bounds R a b t hab).
  have hN := @norm_class_zero_continuous_at R R^o R^o NS NS GS GS U D _ hC ht.
  have hLine := continuous_comp
    (@scalar_line_to_norm_continuous R (segment_retraction a b t))
    (continuous_comp hN (@scalar_norm_to_line_continuous R (E t))).
  exact: (continuous_comp (@segment_retraction_continuous R a b t) hLine).
have hEq t : a <= t <= b -> D t = E t.
  by move=> ht; rewrite /E segment_retraction_id.
have hFTC' := @normed_stieltjes_integral_segment_agreement R R^o NS D E id a b
  (F b-F a) hEq hFTC.
have hRS := normed_stieltjes_scalar_agreement (@identity_locally_finite_variation R) hE hab.
have hV := normed_stieltjes_integral_unique GS hFTC' hRS.
have hI := lebesgue_continuous_segment_integral_including_diagonal hE hab.
rewrite -hV in hI.
apply: (measure_integral_graph_equivalent _ hI)=> t z.
rewrite !partial_function_zero_extension_graph !real_total_integrand_graph.
have he : t \in `[a,b] -> E t = D t.
  rewrite in_itv => ht.
  exact: esym (hEq t ht).
split.
- move=> [[ht hz]|[ht hz]]; [left|right]; split=> //.
  by rewrite -(he ht).
- move=> [[ht hz]|[ht hz]]; [left|right]; split=> //.
  by rewrite he.
Qed.

Variables (n : nat) (U : set (R_n R n)).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).

Theorem gt_7_16_segment_integral (u : X -> R) (Du : X -> Hom X R^o) (x w : X) (r : R) :
  is_inner_convex U ->
  is_norm_class_one_field NX NS U u Du ->
  0 <= r -> U x -> U (x+r*:w) ->
  is_measure_subset_integral (@lebesgue_scalar_measure R) `[0,r]
    (real_total_integrand (fun t => Du (x+t*:w) w)) (u (x+r*:w)-u x)%:E.
Proof.
move=> hV hu hr hx hy.
pose A t := U (x+t*:w).
pose F t := u (x+t*:w).
pose D t := Du (x+t*:w) w.
have hSegment t : 0 <= t <= r -> A t.
  move=> /andP [ht0 ht].
  case: (eqVneq r 0) hr ht hy=> [->|hr'] hr ht hy.
    have -> : t = 0 by apply/eqP; rewrite eq_le ht ht0.
    by rewrite /A scale0r addr0.
  have hPos : 0 < r by rewrite lt_neqAle eq_sym hr' hr.
  have htr : (t/r)*r = t by rewrite divfK.
  have h := hV x (x+r*:w) hx hy (t/r) (divr_ge0 ht0 hr).
  have hOne : t/r <= 1 by rewrite ler_pdivrMr // mul1r.
  have he : (1-t/r) *: x + (t/r) *: (x+r*:w) = x+t*:w.
    by rewrite scalerDr scalerA htr addrA -scalerDl subrK scale1r.
  by rewrite /A -he; exact: h.
have hDirectional := @norm_class_one_directional_continuous R X R^o NX NS GX GS U u Du w hu.
have hCont := @norm_class_zero_along_affine_line R X R^o NX NS GX U (fun y => Du y w) x w hDirectional.
have hAlong t : A t -> has_norm_differential NS NS A F t
    (@scalar_coefficient_linear_map R R^o (D t)).
  move=> ht.
  have h := @norm_differential_along_affine_line R X R^o NX NS GX GS U u x w t
    (Du (x+t*:w)) (norm_class_one_differential hu ht).
  have he : hom_comp (Du (x+t*:w)) (scalar_coefficient_linear_map w) =
    scalar_coefficient_linear_map (D t).
    apply: hom_ext=> s.
    change (Du (x+t*:w) (s*:w) = s *: (Du (x+t*:w) w)).
    by rewrite linearZ.
  by rewrite -he.
have h := @gt_scalar_segment_integral_on_domain A F D 0 r hr hSegment hAlong hCont.
by rewrite /F scale0r addr0 in h.
Qed.
End MeanRay.
