(** Kolasiński, Lemma 9.23. The action of the area integrand
    on a smaller open set is the distributional restriction
    of its action on the larger set. In particular the
    comparison solution is stationary on the smaller ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormDifferentialUP Hom Distributions SmoothTestSpaces
  ContinuousMultilinearOne ContinuousMultilinearSealed TestZeroExtensionSealed
  EuclideanLebesgueDimensions MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralGraphEquivalence SubsetIntegralZeroRemainder
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension ExtendedRealOrderTopology
  SummableRealFunctionUP RealSubsetIntegralGraph CurrentMapDifferential.
From MK2 Require Import EllipticOperators EllipticActionContinuity DecayNegativeNormRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMeanComparisonAction.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation T := (inner_metric_space (IP m)).
Local Notation NX := (inner_norm (IP m)).
Local Notation NY := (inner_norm (IP k)).
Local Notation GX := (inner_norm_real_norm (IP m)).
Local Notation GY := (inner_norm_real_norm (IP k)).
Variables U V : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hV : forall x, V x -> norm_domain_interior NX V x) (inside : U `<=` V).
Local Notation laws W hW := (@distribution_smooth_laws R X Y NX NY GX GY W hW).
Local Notation test W hW := (@distribution_test_space R X Y NX NY GX GY W hW).
Local Notation test_value W hW := (@distribution_test_value R X Y NX NY GX GY W hW).
Local Notation dist W hW := (@distribution_space R X Y NX NY GX GY W hW).
Local Notation value W hW := (@distribution_value R X Y NX NY GX GY W hW).
Local Notation D W hW := (@distribution_smooth_derivatives R X Y NX NY GX GY W hW).
Local Notation derivative_laws W hW := (@distribution_smooth_derivative_laws R X Y NX NY GX GY W hW).
Local Notation ext := (@TestZeroExtension.operator R X Y NX NY GX GY U V hV inside _ _ _ _ (laws U hU) (laws V hV)).
Local Notation restrict := (@mk2_9_23_restrict_distribution R m k U V hU hV inside).
Local Notation Act W hW := (@mk2_6_2_L_action R m k W hW W).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation G W hW f := (@current_map_differential R m k W (test_value W hW f)).
Local Notation Z := (@ContinuousMultilinear.space R 1%N X Y NX NY GX GY).
Local Notation ev := (@ContinuousMultilinear.evaluation R 1%N X Y NX NY GX GY).
Local Notation N := (@ContinuousMultilinear.norm R 1%N X Y NX NY GX GY).
Local Notation hZ := (@ContinuousMultilinear.laws R 1%N X Y NX NY GX GY).
Local Notation op1 := (@continuous_multilinear_one_evaluation R X Y Z NX NY ev N hZ).
Local Notation jet W hW f x := (D W hW 1%N x (smooth_test_inclusion (laws W hW) f)).

Lemma mk2_9_23_extended_test_gradient (theta : test U hU) x :
  (U x -> G V hV (ext theta) x = G U hU theta x) /\
  (V x -> ~ U x -> G V hV (ext theta) x = 0).
Proof.
have [agree off] := @mk2_9_23_extended_test_jet R m k U V hU hV inside theta x.
split.
- move=> Ux.
  have original := @mk2_6_2_test_gradient_value R m k U hU theta x Ux.
  have extended := @mk2_6_2_test_gradient_value R m k V hV (ext theta) x (@inside x Ux).
  by rewrite -original -extended (agree Ux).
move=> Vx not_U.
have extended := @mk2_6_2_test_gradient_value R m k V hV (ext theta) x Vx.
by rewrite -extended (off Vx not_U) linear0.
Qed.

Theorem mk2_9_23_area_action_restriction (dF : H -> Hom H R^o) (F : X -> H) (S : dist V hV) :
  Act V hV dF F S -> Act U hU dF F (restrict S).
Proof.
move=> action theta.
have gradients x := mk2_9_23_extended_test_gradient theta x.
have eval := @distribution_open_restriction_evaluation R X Y NX NY GX GY U V hU hV inside
  _ _ _ _ (laws U hU) (laws V hV) _ _ (derivative_laws U hU) (derivative_laws V hV) S theta.
change (value U hU (restrict S) theta = value V hV S (ext theta)) in eval.
have integrated := action (ext theta).
rewrite setIid in integrated.
rewrite setIid eval.
pose integrand (x : T) := (dF (F x) (G V hV (ext theta) x))%:E.
have vanishes : measure_almost_everywhere_on Leb (V `\` U) [set x | integrand x = 0%E].
  apply: (@measure_almost_everywhere_on_implication R T Leb _ _).2.
  have hm := @euclidean_lebesgue_is_measure R m.
  apply: (@measure_almost_everywhere_mono R T Leb hm _ _ _ (measure_almost_everywhere_true hm)).
  move=> x _ [Vx nUx].
  change ((dF (F x) (G V hV (ext theta) x))%:E = 0%E).
  by rewrite ((gradients x).2 Vx nUx) linear0.
have integrated_total : is_measure_subset_integral Leb V (partial_function_total integrand)
    (- value V hV S (ext theta))%:E.
  apply: (measure_integral_graph_equivalent _ integrated)=> x z.
  case: (pselect (V x))=> Vx.
  - by rewrite !partial_function_zero_extension_on // real_total_integrand_graph.
  by rewrite !partial_function_zero_extension_off.
have cut := @subset_integral_zero_remainder R T Leb (@euclidean_lebesgue_is_measure R m) U V integrand _
  inside vanishes integrated_total.
apply: (measure_integral_graph_equivalent _ cut)=> x z.
case: (pselect (U x))=> Ux.
- rewrite !partial_function_zero_extension_on // real_total_integrand_graph.
  change ((dF (F x) (G V hV (ext theta) x))%:E = z <-> (dF (F x) (G U hU theta x))%:E = z).
  by rewrite ((gradients x).1 Ux).
by rewrite !partial_function_zero_extension_off.
Qed.

End DecayMeanComparisonAction.
