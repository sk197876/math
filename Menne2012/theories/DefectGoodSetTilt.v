(** Menne (2012), proof of 5.7(7), p. 30.
    At points of positive upper density outside B, the
    ball-average tilt satisfies the required bound. The
    other points form a null set for the varifold weight. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import EuclideanInnerProduct InnerMetric InnerNorm HilbertFormCompactness
  NormMetric MetricClosedBalls EuclideanClosedBallCompact RealMetricBackground CompactSupportFunctionUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureDensity MeasureDensityUP
  BorelRegularMeasureUP TopologicalBorel RadonMeasureUP RadonBorelRegularity
  ContinuousRadonDensity DensityCharacteristicIntegral SummableRealFunctionUP
  RealSubsetIntegralGraph RealIntegralFunctionalUP MetricDensities PositiveRadiusLimits PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology AllardRectifiableVarifolds
  AllardRectifiableStructure AllardDisintegration AllardImageVarifoldMaps.
From Menne2012 Require Import ApproximationBadSet DefectGoodPlaneTilt.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DefectGoodSetTilt.
Variables (R : realType) (m n : nat).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation XN := (real_norm_metric_space (inner_norm_real_norm P)).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation ball := (@metric_closed_ball R X).
Variables (V : set GB -> \bar R) (beta : GA -> R).
Local Notation mu := (varifold_weight V).
Local Notation w := (fun z : GB => beta z.2).
Local Notation tilt := (varifold_weight (measure_with_density V (real_total_integrand w))).

(** Source for [allard_tilt_weight_ballE]: Allard 3.5(1)(a), p. 431.
    The weighted mass of a closed ball is the integral used in the
    conditional plane average. The weight is a continuous plane test. *)
Lemma allard_tilt_weight_ballE (x : X) (r : R) :
  is_varifold V -> compactly_supported_continuous_functions beta ->
  (forall S, 0 <= beta S) ->
  fine (tilt (ball x r)) = varifold_ball_integral V x r w.
Proof.
move=> is_V continuous_beta nonnegative_beta.
have measure_V := varifold_measure is_V.
have radon_V := varifold_radon is_V.
have continuous_w : continuous (w : GB -> real_line_metric R).
  move=> z; exact: (continuous_comp (@grassmann_bundle_plane_continuous R n m z) (continuous_beta.1 z.2)).
have nonnegative := @continuous_radon_density_nonnegative R GB V measure_V w
  (fun z => nonnegative_beta z.2).
pose rho := measure_with_density V (real_total_integrand w).
pose K := pi @^-1` ball x r.
have measure_rho := @measure_with_density_is_measure R GB V measure_V _ nonnegative.
have compact_K : compact K := @grassmann_bundle_point_proper R n m _
  (@euclidean_closed_metric_ball_compact R n x r).
have finite : rho K \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_rho K)).
  exact: (@continuous_radon_density_compact_finite R GB V measure_V radon_V w
    continuous_w K compact_K).
have closed_K : closed K.
  exact: (@preimage_closed GB X pi (ball x r)
    (fun z _ => @grassmann_bundle_point_continuous R n m z) (@metric_closed_ball_closed R X x r)).
have meas_K := @borel_regular_borel_measurable R GB V measure_V
  (radon_borel_regular measure_V radon_V) K (closed_borel_set closed_K).
have meas_w := @continuous_radon_density_measurable R GB V measure_V radon_V w continuous_w.
have h := @measurable_density_subset_integral R GB V rho measure_V _ K
  (measure_with_density_laws V _) nonnegative meas_w meas_K.
pose g z := if `[< ball x r z.1 >] then w z else 0.
have on_K z : K z -> g z = w z by move=> hz; rewrite /g asboolT.
have off_K z : ~ K z -> g z = 0 by move=> hz; rewrite /g asboolF.
have hg := (@real_subset_integral_total R GB V K w g (rho K) on_K off_K).1 h.
change (fine (rho K) = radon_value V g).
rewrite -(fineK finite) in hg.
exact: esym (radon_valueP hg).
Qed.

Theorem menne_good_set_plane_tilt (variation : set X -> \bar R) (cylinder : set X) r gamma :
  (m <= n)%N -> is_rectifiable_varifold V -> compactly_supported_continuous_functions beta ->
  (forall S, 0 <= beta S) -> 0 < r ->
  measure_almost_everywhere_on V
    (pi @^-1` menne_approximation_good_set mu variation tilt m cylinder r gamma)
    [set z | beta z.2 <= gamma].
Proof.
move=> dimension rectifiable_V test_beta nonnegative_beta positive_r.
have measure_V := varifold_measure rectifiable_V.1.
have [measure_mu _] := allard_3_1 rectifiable_V.1.
pose A := menne_approximation_good_set mu variation tilt m cylinder r gamma.
pose positive_density := [set x : X | (0 < upper_metric_density m mu x)%E].
have positive_ae : measure_almost_everywhere mu positive_density.
  have density := allard_3_5_1_a_only_if rectifiable_V.
  apply: (measure_almost_everywhere_mono measure_mu _ density)=> x [[c [positive_c density_c]] _].
  have [density_upper _] := (@metric_density_graph R XN m mu x c%:E).1 density_c.
  have upper_eq : @upper_metric_density R XN m mu x = upper_metric_density m mu x by [].
  by change (is_true ((0 < upper_metric_density m mu x)%E)); rewrite -upper_eq density_upper lte_fin.
have good_with_density := @menne_good_plane_tilt R m n V (A `&` positive_density) beta gamma
  dimension rectifiable_V test_beta.
have compare a : (A `&` positive_density) a ->
    exists d, 0 < d /\ forall t, 0 < t < d ->
      varifold_ball_integral V a t w <= gamma * fine (mu (ball a t)).
  move=> [[inside not_bad] density_a].
  exists (2*r); split; first by rewrite mulr_gt0 ?ltr0n.
  move=> t small.
  rewrite -(allard_tilt_weight_ballE a t rectifiable_V.1 test_beta nonnegative_beta).
  rewrite leNgt; apply/negP=> reverse.
  apply: not_bad; split=> //; split=> //.
  by exists t; split=> //; right.
have good_on_density := good_with_density compare.
have no_density : V (pi @^-1` (~` positive_density)) = 0%E := positive_ae.
apply: (measure_null_subset measure_V _ (measure_null_union measure_V good_on_density no_density)).
move=> z [in_A hn]; case: (pselect (positive_density z.1))=> hz.
- by left; split=> //; split.
- by right.
Qed.

End DefectGoodSetTilt.
