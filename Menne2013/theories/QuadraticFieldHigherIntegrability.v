(** Menne (2013), Lemma 3.6, p. 725, and MK2 Lemma 7.6.
    A quadratic coordinate with weak gradient in a finite
    exponent above the dimension belongs to that exponent
    on the ball, by Gilbarg and Trudinger Theorem 7.26. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import EuclideanInnerProduct GrassmannAbbreviations EuclideanLebesgueDimensions
  EuclideanBallVolume InnerNorm InnerMetric InnerNormedTopology HilbertFormCompactness
  RealNormUP NormMetric NormDifferentialUP MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  TotalScalarLpUP TotalScalarLpClosure LinfinitySequenceEnvelope TotalScalarMeasurability MeasureLpAlmostEquality
  FunctionLatticeUP MeasurableFunctionUP MeasurableTotalBasic
  FiniteMeasureBoundedNorm MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP
  RealPower.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyWeakMixedBall PotentialMorreyMollification PotentialLpHolder.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section QuadraticFieldHigherIntegrability.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation ST := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable a : T.
Local Notation B r := [set x : T | NX (x-a) < r].
Local Notation hB r := (@gt_ball_norm_domain_interior R m a r).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation L W p := (total_scalar_lp (mu W) p%:E).

Lemma menne_3_6_quadratic_coordinate_higher_integrability (p r : R) (f : X -> R) (w : 'I_m -> X -> R) :
  (0 < m)%N -> m%:R < p -> 0 < r ->
  L (B r) (2:R) f ->
  (forall j, L (B r) p (w j) /\ has_weak_derivative (hB r) (gt_one_coordinate_multiindex j) f (w j)) ->
  L (B r) p f.
Proof.
move=> hm0 hmP hr hf hw.
pose U := B r.
have [hBnd _] := @gt_7_26_weak_ball_mixed_essential_value_bound R m a p r 2 f w hm0 hmP (ltr1n R 2) hr hf hw.
have [K hK] : exists K : R, measure_almost_everywhere (mu U) [set x : T | `|f x| <= K] by eexists; exact hBnd.
pose C := Num.max 0 K.
have hC0 : 0 <= C by rewrite /C le_max lexx.
have hCap : measure_almost_everywhere (mu U) [set x : T | `|f x| <= C].
  apply: (@measure_almost_everywhere_mono R T (mu U) (hm U) _ _ _ hK)=> x hx.
  apply: le_trans hx _.
  by rewrite /C le_max lexx orbT.
pose mass := @euclidean_unit_ball_volume R m*r^+m.
have hMass : mu U setT=mass%:E.
  rewrite /measure_restrict setIT.
  have e : U = [set x : T | `|x-a| < r] by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE.
  by rewrite e euclidean_ball_measure.
have hM0 : 0 <= mass := mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2) (exprn_ge0 _ (ltW hr)).
have hp1 : 1 <= p by apply: le_trans _ (ltW hmP); rewrite ler1n; exact hm0.
have hC := @finite_measure_constant_integral R T (mu U) (hm U) mass (real_power C p) hMass.
have hi : is_measure_integral (mu U) (real_total_integrand (fun _ : T => real_power `|C| p)) (real_power C p*mass)%:E.
  rewrite (ger0_norm hC0).
  by apply: (measure_integral_graph_equivalent _ hC)=> x y; rewrite real_total_integrand_graph.
have [hLp _] := @gt_scalar_lp_of_power R T (mu U) (hm U) p (fun _ => C) _ hp1
  (mulr_ge0 (real_power_nonnegative _ _) hM0)
  (@measurable_total_constant R T ST (mu U) (hm U) C) hi.
pose g x := Num.min `|f x| C.
have hAbs := @total_scalar_lp_absolute R T (mu U) (hm U) (2:R)%:E f hf.
have hMeas : is_measure_measurable_function (mu U) (total_scalar_function g) :=
  function_lattice_minimum (@total_scalar_measurable_lattice R T (mu U) (hm U)) hAbs.2.1 hLp.2.1.
have hg : L U p g.
  apply: (@total_scalar_lp_domination R T (mu U) (hm U) p%:E _ _ hLp hMeas)=> x.
  by rewrite !ger0_norm ?/g ?le_min ?normr_ge0 ?hC0 // ge_min lexx orbT.
have hAg : measure_almost_equal (mu U) (total_scalar_function g) (total_scalar_function (fun x => `|f x|)).
  apply: (@measure_almost_everywhere_mono R T (mu U) (hm U) _ _ _ hCap)=> x hx.
  exists (`|f x|); split=> //.
  by change (g x=`|f x|); rewrite /g min_l.
have hL := (@total_scalar_lp_finite_equivalence R T (mu U) (hm U) p g).1 hg.
have hfAbs := (@total_scalar_lp_finite_equivalence R T (mu U) (hm U) p (fun x => `|f x|)).2
  (@measure_lp_function_almost_equal R T R^o (fun z : R^o => `|z|) (@scalar_absolute_value_norm R)
    (mu U) (hm U) p _ _ hL hAg).
apply: (@total_scalar_lp_domination R T (mu U) (hm U) p%:E _ _ hfAbs hf.2.1).
by move=> x; rewrite (ger0_norm (normr_ge0 (f x))).
Qed.
End QuadraticFieldHigherIntegrability.
