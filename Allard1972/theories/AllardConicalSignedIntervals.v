(** Allard (1972), proof of 5.2(2)(b), p. 447.
    Restrict the radial distribution identity to a
    half-open interval with compact closure in the
    positive interval. A cutoff equal to one on the
    closure permits arbitrary continuous test weights. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals ereal topology normedtype.
From Federer Require Import RealMetricBackground RealNormUP NormRegularity MeasureUP MeasureBasic
  RadonMeasureUP MeasureIntegralUP SummableRealFunctionUP CompactSupportFunctionUP CompactSupportProducts
  CumulativeIntegrationByParts IntervalBumpFunctions.
From Allard Require Import AllardWeakTopology AllardRadialScalarLocalisation
  AllardConicalSignedContinuous AllardRadialHalfOpenIdentity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConicalSignedIntervals.
Variables (R : realType) (I : finType).
Local Notation S := (real_line_metric R).
Local Notation KC := (@compactly_supported_continuous_functions R S).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Variables (beta : I -> set S -> \bar R) (c : I -> R) (O : set S).

Theorem allard_radial_signed_interval_test_on (a b : R) (w : S -> S) :
  open O -> (forall i, is_measure (beta i)) -> (forall i, is_radon_measure (beta i)) ->
  (forall phi : S -> R, norm_class_all_orders hAbs hAbs setT phi -> KC phi ->
      real_function_support phi `<=` O -> \sum_i c i * radon_value (beta i) phi = 0) ->
  `[a,b] `<=` O -> continuous w ->
  let g := right_half_open_integrand a b w in
  (forall i, is_measure_integral (beta i) (real_total_integrand g) (radon_value (beta i) g)%:E) /\
  \sum_i c i * radon_value (beta i) g = 0.
Proof.
move=> open_O measure_beta radon_beta smooth_identity interval_O continuous_w g.
have [chi [compact_chi _ support_chi _ equal_one]] :=
  @allard_radial_scalar_localisation R O `[a,b] open_O (@segment_compact R a b) interval_O.
pose phi (t : S) := w t*chi t.
have compact_phi := compact_support_continuous_multiplier continuous_w compact_chi.
have support_phi := subset_trans (@real_product_support_right R S w chi) support_chi.
have identity := allard_radial_signed_identity_continuous_on open_O measure_beta radon_beta smooth_identity.
have balance := @allard_radial_half_open_signed_identity_on R I beta c measure_beta radon_beta
  a b phi O identity compact_phi support_phi.
have same : right_half_open_integrand a b phi = g.
  apply: funext=> t; rewrite /g /right_half_open_integrand.
  case: ifP=> // /andP [at' tb].
  have in_segment : (`[a,b]%classic : set S) t by rewrite /= in_itv /= (ltW at') tb.
  by rewrite /phi (equal_one t in_segment) mulr1.
by rewrite same in balance.
Qed.

End ConicalSignedIntervals.
