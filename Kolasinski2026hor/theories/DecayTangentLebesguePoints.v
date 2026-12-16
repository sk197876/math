(** Kolasiński, Lemma 9.6, the differentiability assertion in (8)
    on a finite compact cut. The Borel tangent representative of
    Allard 3.5(1)(b) has Lebesgue points for the centred closed balls
    by Federer 2.9.9. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric NormMetric HilbertFormCompactness
  CompactMetricBounded CompactSetDistanceProfile BorelFunctionUP BorelRegularMeasureUP TopologicalBorel
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureRestriction MeasurePushforward RadonMeasureUP RadonBorelRegularity
  PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP MeasurableDistanceTo RestrictedFunctionMeasurability
  SobolevTaylorMeasurability CharacteristicFunctionUP BoundedSubsetSummability RestrictedIntegralIdentity
  MeasureSubsetIntegral MeasureSplit MeasureLebesgueSet MetricLebesguePoints
  CenteredBallRelations FiniteEuclideanDerivationContext.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds AllardSetVarifold
  AllardRectifiableStructure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayTangentLebesguePoints.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation C := (@centered_closed_ball_relation R X).
Variable V : set GB -> \bar R.
Local Notation mu := (varifold_weight V).
Local Notation tangent := (@approximate_tangent_plane R n k mu).

Theorem mk2_9_6_finite_tangent_lebesgue_points :
  (k <= n)%N -> is_rectifiable_varifold V -> (mu setT < +oo)%E ->
  exists t : X -> GA,
    is_borel_function t /\
    V = measure_pushforward (fun x : X => ((x,t x) : GB)) mu /\
    measure_almost_everywhere mu
      [set a | partial_function_graph tangent a (t a) /\
        measure_lebesgue_set mu C (partial_function_total t) a].
Proof.
move=> dim rectifiable finite_mu.
have [t [borel_t tangent_t push_V]] := allard_3_5_1_b_pushforward dim rectifiable.
have [measure_mu radon_mu] := allard_3_1 rectifiable.1.
have regular_mu := radon_borel_regular measure_mu radon_mu.
have context := finite_euclidean_centered_derivation_context measure_mu regular_mu finite_mu.
have t_measurable := @sobolev_borel_total_measurable R X GA mu measure_mu
  (@borel_regular_borel_measurable R X mu measure_mu regular_mu) t borel_t.
have [base _] := @projection_grassmann_point R n k dim.
have nonempty : [set: GA] !=set0 by exists base.
pose whole : compact_metric_set GA := exist _ setT
  (mem_set (conj (@projection_grassmann_compact R n k) nonempty)).
have [M [M0 bound]] := compact_metric_set_ball_bound whole base.
have [D [countable_D dense_D]] := @projection_grassmann_separable R n k.
have local_integrable (A : set X) : measure_measurable mu A ->
    exists b : R, is_measure_subset_integral mu A (partial_distance_to (partial_function_total t) base) b%:E.
  move=> A_meas.
  pose rho := measure_restrict mu A.
  have measure_rho := measure_restrict_is_measure measure_mu A.
  have finite_rho : (rho setT < +oo)%E.
    by rewrite /rho /measure_restrict setIT; exact: le_lt_trans (measure_mono measure_mu (subsetT A)) finite_mu.
  have measurable_rho := measurable_function_for_restricted_measure measure_mu A
    (@measurable_partial_distance_to R X GA mu (partial_function_total t) base measure_mu t_measurable).
  have chi : is_characteristic_function [set: X] (fun _ : X => (1:R)).
    by constructor=> x hx //; exfalso; exact: (hx I).
  have distance_bound : measure_almost_everywhere rho [set x | exists z : R,
      partial_function_graph (partial_distance_to (partial_function_total t) base) x z%:E /\
      `|z| <= M * 1].
    apply: (measure_almost_everywhere_mono measure_rho _ (measure_almost_everywhere_true measure_rho)).
    move=> x _; exists (mdist (t x) base); split.
    + by exists (t x); split.
    by rewrite ger0_norm ?mdist_ge0 // mulr1 metric_sym; exact: bound (t x) I.
  have [b integral] := @bounded_supported_partial_summable R X rho _ setT _ M
    measure_rho (measure_measurable_whole measure_rho) finite_rho chi (ltW M0) measurable_rho distance_bound.
  exists b; exact: ((@restricted_integral_zero_extension_iff R X mu measure_mu A _ b%:E A_meas).1 integral).
have leb := @metric_lebesgue_points_almost_everywhere R X GA mu C
  (partial_function_total t) base D context t_measurable countable_D dense_D (fun A _ => local_integrable A).
exists t; split=> //; split=> //.
have both := measure_almost_everywhere_and measure_mu tangent_t leb.
apply: (measure_almost_everywhere_mono measure_mu _ both)=> a [[S [at_a equal]] leb_a].
by split=> //; change (t a = S) in equal; rewrite equal.
Qed.

End DecayTangentLebesguePoints.
