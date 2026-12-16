(** MK2, Corollary 3.17. A continuous representative of a
    Lipschitz path's derivative is the actual derivative.
    This is the one-dimensional fundamental theorem, with
    interval integrals of the conull derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import RealMetricBackground SegmentAverage LebesgueScalarMeasure
  EuclideanLebesgueBoxes PartialFunctionBasic MeasureUP MeasureRestriction MeasureAlmostUP
  MeasureAlmostBasic RestrictedAlmostEverywhere MeasureSubsetIntegral MeasureIntegralAlmostEquality
  RestrictedIntegralIdentity SummableRealFunctionUP
  LipschitzRealAbsoluteContinuity RealAbsoluteContinuityUP RealCurveDerivativeIntegrands
  RealCurveDerivativeUP RealIncrementDifferentiation.
From MK2 Require Import ReachScalarPrimitive.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachContinuousVelocity.
Variable R : realType.
Local Notation U := (real_line_metric R).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation hmu := (@lebesgue_scalar_is_measure R).
Local Notation Interval a b := (`[a,b] : set U).
Local Notation Int f a b z :=
  (is_measure_subset_integral mu (Interval a b) (real_total_integrand f) z%:E).

Lemma mk2_lipschitz_curve_integral_of_velocity (f v:U->R) (L a b : R) :
  0<=L -> (forall s t, `|f s-f t|<=L*`|s-t|) ->
  a<b ->
  measure_almost_everywhere_on mu (Interval a b) [set t | has_real_curve_derivative f t (v t)] ->
  Int v a b (f b-f a).
Proof.
move=> hL hLip hab hV.
have hPr := @lipschitz_real_derivative_integral_increment R f L a b hL hLip hab.
have hI := hPr b (ltW hab) (lexx _).
pose B := Interval a b.
pose nu := measure_restrict mu B.
have hn := measure_restrict_is_measure hmu B.
have hB := @lebesgue_scalar_segment_measurable R a b.
have hIff p z := @restricted_integral_zero_extension_iff R U mu hmu B p z hB.
apply: (hIff _ _).1.
apply: (measure_integral_almost_equal hn ((hIff _ _).2 hI)).
have hAE : measure_almost_everywhere nu [set t | has_real_curve_derivative f t (v t)] := hV.
apply: (measure_almost_everywhere_mono hn _ hAE)=> t hD.
exists (v t)%:E; split; last exact/real_total_integrand_graph.
by exists (v t); split.
Qed.

Lemma mk2_lipschitz_curve_derivative_continuous_representative
    (f v:U->R) L (x:U) :
  0 <= L -> (forall s t, `|f s-f t| <= L*`|s-t|) ->
  measure_almost_everywhere_on mu (Interval 0 1) [set t | has_real_curve_derivative f t (v t)] ->
  0 < x < 1 ->
  (forall e : R, 0<e -> exists r : R, 0<r /\
    forall y : U, 0<=y<=1 -> `|y-x|<r -> `|v y-v x|<e) ->
  has_real_curve_derivative f x (v x).
Proof.
move=> hL hLip hD /andP [hx0 hx1] hC.
apply: interval_increment_bounds_derivative=> e he.
have [r [hr hNear]] := hC _ he.
pose d := Num.min r (Num.min x (1-x)).
have hd : 0 < d by rewrite /d !lt_min hr hx0 subr_gt0.
have hdr : d<=r by rewrite /d ge_min lexx.
have hdx : d<=x by rewrite /d !ge_min lexx orbT.
have hdx' : d<=1-x by rewrite /d !ge_min lexx !orbT.
exists d; split=> // a b /andP [hax hxb] /andP [hab hWidth].
have hAB : a<b by move: hab; rewrite subr_gt0.
have ha : 0<=a by lra.
have hb : b<=1 by lra.
have hSub : Interval a b `<=` Interval 0 1.
  move=> t; rewrite /= !in_itv /= => /andP [hat htb].
  by rewrite (le_trans ha hat) (le_trans htb hb).
have hDer : measure_almost_everywhere_on mu (Interval a b)
    [set t | has_real_curve_derivative f t (v t)].
  apply: (@measure_null_subset R U mu hmu _ _ _ hD)=> t [ht hn].
  exact (conj (hSub t ht) hn).
have hInt := mk2_lipschitz_curve_integral_of_velocity hL hLip hAB hDer.
have hBound : measure_almost_everywhere_on mu (Interval a b)
    [set t | v x-e<=v t<=v x+e].
  apply/(measure_almost_everywhere_on_implication _ _ _).
  apply: (measure_almost_everywhere_mono hmu _ (measure_almost_everywhere_true hmu)).
  move=> t _ ht.
  have /andP [hat htb] : a <= t <= b by move: ht; rewrite /= in_itv.
  have hDist : `|t-x| < r.
    apply: le_lt_trans _ (lt_le_trans hWidth hdr).
    rewrite ler_norml; apply/andP; split; lra.
  have h := hNear t (hSub t ht) hDist.
  move: h; rewrite ltr_norml=> /andP [h1 h2].
  apply/andP; split; lra.
exact: (andP (mk2_interval_integral_bound (ltW hAB) hInt hBound)).
Qed.
End ReachContinuousVelocity.
