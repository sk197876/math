(** Menne (2012), Lemma 6.1, p. 37, in the smooth vector-valued
    case with output exponent two and base dimension greater
    than two. Combine the segment estimate from Gilbarg–Trudinger
    7.16 with O'Neil's strong convolution estimate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  Hom RealMetricBackground NormMetric HilbertFormCompactness RealPower EuclideanLebesgueDimensions EuclideanBallVolume
  BorelFunctionUP MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  PartialFunctionBasic SummableRealFunctionUP
  MeasureVectorIntegralUP NormClassOneUP InnerConvex.
From Menne2012 Require Import InterpolationVectorMeanPotential InterpolationStrongPotential.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationVectorStrongMean.
Variables (R : realType) (m k : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation X := (inner_metric_space (IP m)).
Local Notation Y := (real_norm_metric_space (inner_norm_real_norm (IP k))).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variables (U A : set X) (u : E m -> E k) (Du : E m -> Hom (E m) (E k)).
Variable f : X -> real_line_metric R.
Variables (a : E k) (diam volume_U volume_A p : R).
Local Notation mu := (measure_restrict Leb U).
Local Notation mean := (volume_A^-1*:a).
Local Notation c := (diam^+m/(m%:R*volume_A)).
Local Notation v x := (N k (u x-mean)).
Local Notation q := ((m%:R-1)/(m%:R) : R).
Local Notation K := (real_power (euclidean_unit_ball_volume R m) q*(1-q)^-1).
Local Notation cap B := (real_power 2 p*(real_power K p*(real_power (p/(p-1)) p*B))).
Local Notation int f := (real_total_integrand f).
Local Notation power f p := (fun x => real_power `|f x| p).
Local Notation square := (fun x : X => (v x)^+2).

Theorem menne_6_1_smooth_vector_strong_mean (M L1 B : R) :
  (2 < m)%N -> 1 < p -> p < 2 -> p^-1 = 1/2+(m%:R)^-1 ->
  0 < diam -> 0 < volume_A -> open U -> is_inner_convex U ->
  measure_measurable Leb A -> A `<=` U -> (forall x y, U x -> U y -> N m (y-x) <= diam) ->
  is_norm_class_one_field (N m) (N k) setT u Du ->
  is_borel_function f -> (forall y, 0 <= f y) -> (forall y, U y -> f y <= M) ->
  (forall y z, U y -> N k (Du y z) <= f y*N m z) ->
  measure_restrict Leb A setT = volume_A%:E -> mu setT=volume_U%:E ->
  is_measure_vector_integral (measure_restrict Leb A) (partial_function_total (u : X -> Y)) a ->
  0 <= M -> is_borel_function (square : X -> real_line_metric R) ->
  is_measure_integral mu (int f) L1%:E -> is_measure_integral mu (int (power f p)) B%:E ->
  exists w : R, is_measure_integral mu (int square) w%:E /\
    0 <= w /\ w <= c^+2*(real_power (real_power ((p/2)*cap B) p^-1) (2-p) * cap B).
Proof.
move=> dim p1 p2 exp diam0 volume0 open_U convex measured_A inside diameter smooth borel_f f0 upper derivative
  area_A area_U average M0 borel_square integral_f integral_power.
have finite_U : (Leb U < +oo)%E by move: area_U; rewrite /measure_restrict setIT=> ->; exact: ltry.
have m0 : (0 < m)%N := ltn_trans (ltn_trans (ltnSn 0) (ltnSn 1)) dim.
have c0 : 0 <= c by rewrite /c divr_ge0 ?exprn_ge0 ?mulr_ge0 ?ler0n ?ltW.
apply: (@menne_6_1_strong_mean_potential R m U f (fun x => v x) c p M L1 B
  dim p1 p2 exp open_U finite_U c0 M0 borel_f f0 upper (fun x => inner_norm_nonnegative (IP k) _) borel_square
  integral_f integral_power).
move=> x w Ux w0 potential.
exact: (@menne_6_1_smooth_vector_mean_potential R m k U A x u Du f a diam volume_U volume_A w M
  m0 diam0 volume0 open_U convex Ux measured_A inside (fun y Uy => diameter x y Ux Uy)
  smooth borel_f f0 upper derivative area_A area_U average w0 potential).
Qed.

End InterpolationVectorStrongMean.
