(** Allard (1972), proof of 5.5(1), p. 451, using 3.2(2).
    Similarities leave the dimension-k density unchanged at
    corresponding points. The weight gains the factor c^k
    and the radius gains the factor c. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricClosedBalls EuclideanClosedBallCompact EuclideanBallVolume MetricDensities
  PositiveRadiusLimits PositiveRadiusEventualCongruence
  MeasureUP MeasureBasic RadonMeasureUP PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardVarifoldBlowup
  AllardLocalVarifoldSimilarity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BlowupMetricDensity.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation B := (@metric_closed_ball R X).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Variables (W : set GB -> \bar R) (a : X) (c : R).
Local Notation f := (allard_similarity c a).
Local Notation mu := (varifold_weight W).
Local Notation nu := (varifold_weight (varifold_blowup W a c)).

Local Lemma allard_positive_radius_values_divide (u : R -> \bar R) (t : R) : 0 < c ->
  positive_radius_values (fun r => u (r/c)) t = positive_radius_values u (t/c).
Proof.
move=> c0; apply/seteqP; split=> _ [r [/andP [r0 rt] ->]].
- exists (r/c); split=> //.
  by rewrite divr_gt0 ?ltr_pM2r ?invr_gt0.
- exists (r*c); split; last first.
    change (u r = u ((r*c)/c)); by rewrite -mulrA mulfV ?gt_eqF // mulr1.
  have rt' : r*c < t by move: rt; rewrite ltr_pdivlMr.
  apply/andP; split; [exact: mulr_gt0 r0 c0|exact: rt'].
Qed.

Local Lemma allard_positive_radius_limits_divide (u : R -> \bar R) : 0 < c ->
  positive_radius_upper_limit (fun r => u (r/c)) = positive_radius_upper_limit u /\
  positive_radius_lower_limit (fun r => u (r/c)) = positive_radius_lower_limit u.
Proof.
move=> c0.
have scales (P : (set (\bar R)) -> \bar R) :
  [set b | exists e : R, 0 < e /\ b = P (positive_radius_values (fun r => u (r/c)) e)] =
  [set b | exists e : R, 0 < e /\ b = P (positive_radius_values u e)].
  apply/seteqP; split=> _ [e [e0 ->]].
  - exists (e/c); split; first by rewrite divr_gt0.
    by rewrite allard_positive_radius_values_divide.
  - exists (e*c); split; first by rewrite mulr_gt0.
    by rewrite allard_positive_radius_values_divide // -mulrA mulfV ?gt_eqF // mulr1.
split.
- by rewrite /positive_radius_upper_limit scales.
- by rewrite /positive_radius_lower_limit scales.
Qed.

Theorem allard_blowup_metric_densities (y : X) : is_varifold W -> 0 < c ->
  upper_metric_density k nu (f y) = upper_metric_density k mu y /\
  lower_metric_density k nu (f y) = lower_metric_density k mu y.
Proof.
move=> is_W c0.
have [measure_mu radon_mu] := allard_3_1 is_W.
have ratio r : 0 < r -> metric_ball_density k nu (f y) r = metric_ball_density k mu y (r/c).
  move=> r0.
  have pre : [set x : X | B (f y) r (f x)] = B y (r/c).
    apply/seteqP; split=> x; change (mdist (f y : X) (f x : X) <= r -> mdist y x <= r/c) ||
      change (mdist y x <= r/c -> mdist (f y : X) (f x : X) <= r);
      by rewrite (@allard_similarity_distance R n c a c0) ler_pdivlMr // (mulrC (mdist y x) c).
  have positive_radius : 0 < r/c by rewrite divr_gt0.
  have finite : mu (B y (r/c)) \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)).
    exact: (radon_compact_finite radon_mu (@euclidean_closed_metric_ball_compact R n y (r/c))).
  have den1 := metric_ball_density_denominator_positive k r0.
  have den2 := metric_ball_density_denominator_positive k positive_radius.
  rewrite /metric_ball_density (varifold_blowup_weight _ _ is_W c0) pre -(fineK finite).
  rewrite !inver ?gt_eqF // -!EFinM; congr (_%:E).
  have alpha0 := (euclidean_unit_ball_volumeE R k).2.
  rewrite exprMn exprVn; field; by rewrite ?mulf_neq0 ?gt_eqF ?exprn_gt0.
have [upper lower] := @positive_radius_limits_eventual_congr R (metric_ball_density k nu (f y))
  (fun r => metric_ball_density k mu y (r/c)) 1 ltr01 (fun r hr => ratio r (andP hr).1).
have [upper' lower'] := allard_positive_radius_limits_divide (metric_ball_density k mu y) c0.
by rewrite /upper_metric_density /lower_metric_density upper lower upper' lower'.
Qed.

Corollary allard_blowup_metric_density (y : X) (d : \bar R) : is_varifold W -> 0 < c ->
  partial_function_graph (metric_density k nu) (f y) d <-> partial_function_graph (metric_density k mu) y d.
Proof.
move=> is_W c0; have [upper lower] := allard_blowup_metric_densities y is_W c0.
by rewrite !metric_density_graph upper lower.
Qed.

End BlowupMetricDensity.
