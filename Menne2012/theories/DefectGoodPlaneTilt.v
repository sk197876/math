(** Menne (2012), proof of 5.7(7), p. 30.
    The bounds for mean tilt on balls give the tilt bound
    on the tangent planes, by the varifold disintegration
    of Allard 3.5(1)(a)–(b). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology normedtype lra.
From Federer Require Import EuclideanInnerProduct InnerMetric MetricClosedBalls
  EuclideanClosedBallCompact CompactSupportFunctionUP MeasureUP MeasureBasic
  RadonMeasureUP RadonBorelRegularity MeasureAlmostUP MeasureAlmostBasic
  MeasurePushforward PartialFunctionUP PartialFunctionBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds
  AllardDisintegration AllardRectifiableStructure AllardRectifiableDisintegration
  AllardWeightDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DefectGoodPlaneTilt.
Variables (R : realType) (m n : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation ball := (@metric_closed_ball R X).
Variable V : set GB -> \bar R.
Local Notation mu := (varifold_weight V).

Theorem menne_good_plane_tilt (A : set X) (beta : GA -> R) (epsilon : R) :
  (m <= n)%N -> is_rectifiable_varifold V -> compactly_supported_continuous_functions beta ->
  (forall a, A a -> exists d, 0 < d /\ forall r, 0 < r < d ->
    varifold_ball_integral V a r (fun z : GB => beta z.2) <= epsilon * fine (mu (ball a r))) ->
  measure_almost_everywhere_on V (pi @^-1` A) [set z | beta z.2 <= epsilon].
Proof.
move=> dimension rectifiable_V test_beta ball_bound.
have [measure_mu radon_mu] := allard_3_1 rectifiable_V.1.
have compact_finite C := @radon_compact_finite R X mu radon_mu C.
have positive_ball := @allard_weight_positive_balls R n mu measure_mu
  (radon_borel_regular measure_mu radon_mu) compact_finite.
have disintegrates := @allard_3_5_1_a_disintegration R n m V dimension rectifiable_V.
have [t [_ tangent_agrees image_V]] := allard_3_5_1_b_pushforward dimension rectifiable_V.
have almost := measure_almost_everywhere_and measure_mu positive_ball
  (measure_almost_everywhere_and measure_mu disintegrates tangent_agrees).
have bound_on_t : measure_almost_everywhere_on mu A [set a | beta (t a) <= epsilon].
  apply: (measure_almost_everywhere_on_implication _ _ _).2.
  apply: (measure_almost_everywhere_mono measure_mu _ almost).
  move=> a [positive_a [[S [tangent_S limit_S]] [T [tangent_T value_t]]]] in_A.
  have limit := (limit_S beta test_beta).1.
  have same := partial_function_single_valued tangent_S tangent_T.
  change (t a = T) in value_t.
  change (is_true (beta (t a) <= epsilon)).
  rewrite value_t -same.
  have [d [positive_d small]] := ball_bound a in_A.
  case: (lerP (beta S) epsilon)=> // above.
  have difference_positive : 0 < beta S - epsilon by rewrite subr_gt0.
  have /(@cvgrPdist_lt R R^o) near_limit := limit.
  have [r [close [positive_r small_r]]] := @filter_ex _ _ (at_right_proper_filter (0 : R)) _
    (filterI (near_limit _ difference_positive)
      (filterI (@nbhs_right_gt R 0) (@nbhs_right_lt R 0 d positive_d))).
  have inside : 0 < r < d by apply/andP; split.
  have finite : mu (ball a r) \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)).
    exact: (compact_finite _ (@euclidean_closed_metric_ball_compact R n a r)).
  have positive : 0 < fine (mu (ball a r)).
    rewrite -lte_fin (fineK finite); exact: positive_a (andP inside).1.
  have quotient_le : varifold_quotient V a beta r <= epsilon.
    by rewrite /varifold_quotient ler_pdivrMr //; exact: small inside.
  have h := ler_norm (beta S - varifold_quotient V a beta r).
  have lower := lerB (lexx (beta S)) quotient_le.
  by move: close; rewrite ltNge (le_trans lower h).
rewrite /measure_almost_everywhere_on image_V /measure_pushforward.
exact: bound_on_t.
Qed.

End DefectGoodPlaneTilt.
