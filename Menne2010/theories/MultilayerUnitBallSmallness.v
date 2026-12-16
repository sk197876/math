(** Menne (2010), proof of Lemma 3.6, pp. 381–382. The closed
    ball estimates at smaller radii bound the variation and the
    tilt on the open ball at the selected radius. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricClosedBalls CoveringFamilyUP MeasureUP MeasureBasic RadonMeasureUP BorelRegularMeasureUP
  ExtendedPositivePower RealPower.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional.
From Menne2010 Require Import MultilayerStatements MultilayerFirstCrossing MultilayerTiltMeasure
  ConeLowerBoundProof.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OpenBallBounds.
Variables (R : realType) (X : metricType R) (a : X).
Variables (mu : set X -> \bar R) (r : R) (M : \bar R).

Lemma menne_open_ball_bound_from_closed :
  is_measure mu -> (forall G, open G -> measure_measurable mu G) -> 0 < r ->
  (forall p, 0 < p < r -> (mu (@metric_closed_ball R X a p) <= M)%E) ->
  (mu (@metric_open_ball R X a r) <= M)%E.
Proof.
move=> measure_mu measured r0 bound; rewrite leNgt; apply/negP=> above.
have measured_union p : measure_measurable mu (\bigcup_(x in [set a]) @metric_open_ball R X x p).
  by rewrite bigcup_set1; exact: measured _ (metric_open_ball_open a p).
have smaller := @menne_3_6_measurable_ball_union_left_order_limit R X [set a] mu r
  measure_mu measured_union r0 M.
rewrite bigcup_set1 in smaller.
have [p [range too_large]] := smaller above.
rewrite bigcup_set1 in too_large.
have subset_ball : @metric_open_ball R X a p `<=` @metric_closed_ball R X a p.
  by move=> x near; exact: ltW near.
have upper := le_trans (@measure_mono R X mu measure_mu _ _ subset_ball) (bound p range).
by move: (lt_le_trans too_large upper); rewrite ltxx.
Qed.

End OpenBallBounds.

Section MultilayerSmallnessOnOpenBalls.
Variables (R : realType) (k l : nat).
Local Notation n := (k.+1+l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k.+1).
Variables (T : projection_grassmann R n k.+1) (V : set GB -> \bar R) (a : X).
Local Notation B r := (@metric_open_ball R X a r).
Local Notation K r := (@metric_closed_ball R X a r).
Local Notation mu := (varifold_weight V).
Local Notation variation := (@total_first_variation R n k.+1 V).
Local Notation tilt := (menne_tilt_measure T V).
Local Notation exponent := (1-k.+1%:R^-1).

Theorem menne_3_6_open_ball_smallness (r epsilon M : R) :
  is_varifold V -> 0 < r -> 0 <= epsilon -> 0 <= M -> (mu (B r) <= M%:E)%E ->
  (forall p, 0 < p < r -> @menne_good_ball R k.+1 l mu variation tilt epsilon a p) ->
  (variation (B r) <= (epsilon*real_power M exponent)%:E)%E /\ (tilt (B r) <= (epsilon*M)%:E)%E.
Proof.
move=> is_V r0 eps0 M0 mass smallness.
have [measure_mu _] := allard_3_1 is_V.
have weight p : p < r -> (mu (K p) <= M%:E)%E.
  move=> pr; apply: le_trans _ mass.
  by apply: (@measure_mono R X mu measure_mu)=> x near; exact: le_lt_trans near pr.
have [measure_tilt radon_tilt] := menne_tilt_measure_radon T is_V.
split.
- apply: (menne_open_ball_bound_from_closed (total_first_variation_is_measure is_V) _ r0).
  + move=> G open_G.
    exact: (@borel_regular_open_measurable R X variation (total_first_variation_borel_regular is_V) G open_G).
  + move=> p range.
    have mass_p := weight p (andP range).2.
    have positive_p := @measure_nonnegative R X mu measure_mu (K p).
    have finite_p : mu (K p) \is a fin_num by rewrite ge0_fin_numE //; exact: le_lt_trans mass_p (ltry _).
    have bound := (smallness p range).1.
    rewrite -(fineK finite_p) lee_fin in mass_p positive_p.
    rewrite -(fineK finite_p) /= -EFinM in bound.
    apply: le_trans bound _; rewrite lee_fin.
    exact: (@ler_wpM2l R epsilon eps0 _ _ (menne_power_monotone (ltn0Sn k) positive_p mass_p)).
- apply: (menne_open_ball_bound_from_closed measure_tilt _ r0).
  + move=> G open_G.
    exact: (@radon_open_measurable R X tilt radon_tilt G open_G).
  + move=> p range.
    have bound := (smallness p range).2.
    apply: le_trans bound _.
    rewrite EFinM; apply: lee_wpmul2l; first by rewrite lee_fin.
    exact: weight p (andP range).2.
Qed.

End MultilayerSmallnessOnOpenBalls.
