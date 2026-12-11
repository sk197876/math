(** Allard (1972), proof of 5.1(1), pp. 444–445.
    Bound the logarithmic rate in the integrating
    factor by the variation on the outer ball divided
    by the mass of the inner ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanClosedBallCompact MetricClosedBalls HilbertFormCompactness RealMetricBackground
  MeasureUP MeasureBasic RadonMeasureUP MeasureSupportUP MeasureSupport IsotropyGroupTopology
  MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRadialCumulativeMeasures
  AllardRadialVariationCumulative AllardRadialVariationBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialLogarithmicRate.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation GB := (grassmann_bundle R n k).
Local Notation cb r := (@metric_closed_ball R X 0 r).
Variables (V : set GB -> \bar R) (variation : set X -> \bar R) (eta : E -> E).
Local Notation mass t := (fine (varifold_weight V (cb t))).
Local Notation moment t := (allard_radial_variation_cumulative eta variation t).
Local Notation rate t := (moment t/(t*mass t)).

Lemma allard_radial_mass_positive_from_support (r : R) :
  is_varifold V -> (exists x : X, measure_support (varifold_weight V) x /\ mdist (0 : X) x < r) ->
  0 < mass r.
Proof.
move=> is_V [x [in_support near]].
have [measure_V radon_V] := allard_3_1 is_V.
pose U := [set y : X | mdist (0 : X) y < r].
have not_zero : varifold_weight V U <> 0%E.
  exact: (proj1 (measure_support_neighborhood_law (measure_support_specification (varifold_weight V)) x)
    in_support U (@metric_open_ball_open R X 0 r) near).
have positive_U : (0 < varifold_weight V U)%E.
  rewrite lt_def (measure_nonnegative measure_V U) andbT.
  by apply/eqP=> h; apply: not_zero; symmetry.
have positive_ball : (0 < varifold_weight V (cb r))%E.
  apply: lt_le_trans positive_U (measure_mono measure_V _).
  by move=> y hy; exact: ltW hy.
have finite_mass : varifold_weight V (cb r) \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_V (cb r))).
  exact: (radon_compact_finite radon_V (@euclidean_closed_metric_ball_compact R n 0 r)).
by move: positive_ball; rewrite -(fineK finite_mass) lte_fin.
Qed.

Theorem allard_radial_logarithmic_rate_bound (r s t : R) :
  is_varifold V -> is_measure variation -> is_radon_measure variation ->
  (forall x, N (eta x) <= 1) ->
  (forall v, is_measure_measurable_function variation
    (real_total_integrand (fun x : X => @euclidean_inner_product R n v (eta x)))) ->
  0 < r -> 0 < mass r -> r <= t -> t <= s ->
  0 < t*mass t /\ `|rate t| <= fine (variation (cb s))/mass r.
Proof.
move=> is_V measure_var radon_var eta_bound eta_meas r0 mr0 r_t t_s.
have [measure_V radon_V] := allard_3_1 is_V.
have monotone_ball (A : set X -> \bar R) u v :
    is_measure A -> is_radon_measure A -> u <= v -> fine (A (cb u)) <= fine (A (cb v)).
  move=> hm hr huv.
  have finite j : A (cb j) \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative hm (cb j))).
    exact: (radon_compact_finite hr (@euclidean_closed_metric_ball_compact R n 0 j)).
  apply: (@fine_le R _ _ (finite u) (finite v)).
  apply: (@measure_mono R X A hm (cb u) (cb v))=> x hx; exact: (le_trans hx huv).
have t0 := lt_le_trans r0 r_t.
have compare_mass := monotone_ball (varifold_weight V) r t measure_V radon_V r_t.
have mt0 := lt_le_trans mr0 compare_mass.
have positive := mulr_gt0 t0 mt0.
split; first exact: positive.
have compare_var := monotone_ball variation t s measure_var radon_var t_s.
have norm_bound := @allard_radial_variation_cumulative_bound R n variation eta t
  measure_var radon_var eta_bound eta_meas t0.
have nonnegative_inverse : 0 <= (t*mass t)^-1 by rewrite invr_ge0; exact: ltW positive.
rewrite normrM (ger0_norm nonnegative_inverse) (ler_pdivrMr _ _ positive).
have W0 : 0 <= fine (variation (cb s)) := fine_ge0 (measure_nonnegative measure_var (cb s)).
have bound : `|moment t| <= t * fine (variation (cb s)).
  exact: (le_trans norm_bound (ler_wpM2l (ltW t0) compare_var)).
apply: le_trans bound _.
have eq :
    fine (variation (cb s))/mass r*(t*mass t) =
    (t*fine (variation (cb s)))*(mass t/mass r) by ring.
rewrite eq -{1}(mulr1 (t*fine (variation (cb s)))).
apply: ler_wpM2l; first exact: mulr_ge0 (ltW t0) W0.
by rewrite ler_pdivlMr // mul1r.
Qed.

End RadialLogarithmicRate.
