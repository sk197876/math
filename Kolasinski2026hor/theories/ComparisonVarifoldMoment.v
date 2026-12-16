(** Kolasiński, Corollary 9.4. Transfer the projected moment
    estimate to the set varifold of the carrier using the a.e. tangent
    plane and Allard's integration formula. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric EuclideanLebesgueDimensions
  HausdorffMeasure LipschitzUP BorelFunctionUP RealMetricBackground
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic RestrictedAlmostEverywhere
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralAlmostEquality CountablyMeasurableUP
  PartialFunctionUP SummableRealFunctionUP SummableRealArithmetic RealPower RealPowerHalfNatural.
From Allard Require Import AllardGrassmann AllardSetVarifold AllardRectifiableVarifolds.
From MK2 Require Import ComparisonProjectedIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonVarifoldMoment.
Variables (R : realType) (k n Q : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation HK := (@hausdorff_measure R (X n) k).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Variables (A : set (X k)) (C : set (X n)) (p : X n -> X k) (t : X n -> GA).
Variables (f : X k -> R) (tilt : GB -> R).
Local Notation V := (@set_varifold R n k C).
Local Notation mu := (measure_restrict Leb A).
Local Notation nu := (measure_restrict HK C).
Local Notation plane := (@approximate_tangent_plane R n k nu).
Local Notation g := (fun z : X n => Num.sqrt (2*Q%:R)*tilt (z, t z)).
Local Notation power r := (fun z : GB => real_power (tilt z) r).
Local Notation level f d := [set x | d < f x].

Theorem mk2_9_4_comparison_varifold_moment (r a b : R) :
  (k <= n)%N -> (0 < Q)%N -> 0 < r -> @is_locally_rectifiable_set R n k C ->
  is_metric_lipschitz_bound setT p 1 ->
  measure_countably_measurable mu setT -> measure_countably_measurable nu setT ->
  (forall z, 0 <= tilt z) -> (forall x, 0 <= f x) ->
  @is_borel_function GB (real_line_metric R) (power r) ->
  measure_almost_everywhere nu [set z | partial_function_graph plane z (t z)] ->
  (forall d, measure_measurable mu (level f d)) -> (forall d, measure_measurable nu (level g d)) ->
  (forall d, 0 < d -> Leb ((A `&` level f d) `\` (p @` (C `&` level g d))) = 0%E) ->
  is_measure_integral mu (real_total_integrand (fun x => real_power (f x) r)) a%:E ->
  is_measure_integral V (real_total_integrand (power r)) b%:E ->
  a <= real_power (2*Q%:R) (r/2)*b.
Proof.
move=> dim Q0 r0 rect_C lips count_mu count_nu tilt0 f0 power_borel tangents measured_f measured_g inclusion I_f I_V.
have measure_nu := measure_restrict_is_measure (@hausdorff_measure_is_measure R (X n) k) C.
have pulled := (@set_varifold_integral R n k C (power r) dim rect_C power_borel _).1 I_V.
have agreement : measure_almost_equal nu (set_tangent_integrand C (power r))
    (real_total_integrand (fun z => power r (z,t z))).
  apply: (measure_almost_everywhere_mono measure_nu _ tangents)=> z hz.
  exists (power r (z,t z))%:E; split; last by rewrite real_total_integrand_graph.
  by exists (t z); split.
have pulled_value := measure_integral_almost_equal measure_nu pulled agreement.
pose c := real_power (Num.sqrt (2*Q%:R)) r.
have scaled := @real_total_integral_scale R (X n) nu measure_nu _ _ c pulled_value.
have integral_g : is_measure_integral nu (real_total_integrand (fun z => real_power (g z) r)) (c*b)%:E.
  apply: (@measure_integral_graph_equivalent R (X n) nu _ _ _ _ scaled)=> z value.
  by rewrite !real_total_integrand_graph /c real_power_product ?sqrtr_ge0 ?tilt0.
have g0 z : 0 <= g z := mulr_ge0 (sqrtr_ge0 _) (tilt0 _).
have compared := @mk2_9_4_projected_moment_comparison R k n A C p f g r a%:E (c*b)%:E
  r0 lips count_mu count_nu f0 g0 measured_f measured_g inclusion I_f integral_g.
rewrite lee_fin in compared.
have Qpos : 0 < (2:R)*Q%:R by rewrite mulr_gt0 ?ltr0n.
have half_pos : (0 < 1/2 :> R) by rewrite divr_gt0 ?ltr0n.
have c_eq : c = real_power (2*Q%:R) (r/2).
  rewrite /c -(real_power_positive_square_root Qpos) real_power_positive_iterate ?ltW //.
  congr (real_power _ _); ring.
by rewrite -c_eq.
Qed.

End ComparisonVarifoldMoment.
