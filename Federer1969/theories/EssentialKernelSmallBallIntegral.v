(** Federer (1969), 5.2.7, p. 542: the local integral of the
    kernel norm over a ball about the origin tends to zero with its radius. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness RealNormUP NormMetric EuclideanLebesgueDimensions
  EuclideanClosedBallGrowth EuclideanNormClosedBalls EuclideanDistributionMeasureContext
  SmoothCompactSet MetricClosedBalls TopologicalBorel LocallyIntegrableVectorFieldUP
  MeasureUP MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralAbsoluteContinuity
  MeasureIntegralGraphEquivalence PartialAbsolutePartsGraph PartialFunctionUP
  PartialZeroExtension RealSubsetIntegralGraph SummableRealFunctionUP ExtendedRealOrderTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section KernelSmallBall.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation T := (real_norm_metric_space hN).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation ball := (fun r=>@metric_closed_ball R T 0 r).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Variable K : X -> V.

(** Source for [essential_kernel_small_ball_norm_integral]: Federer
    5.2.7, p. 542, the step from local summability of the kernel norm
    to continuity of convolution. The absolute continuity of the
    Lebesgue integral in 2.4.11, pp. 85–86, controls the singular part. *)
Lemma essential_kernel_small_ball_norm_integral (e:R) :
  (0<m)%N -> 0<e ->
  @is_locally_integrable_vector_field R X V N NV hN hNV mu K ->
  exists d:R, 0<d /\ forall r, 0<r -> r<=d ->
    exists a:R, is_measure_integral mu (real_total_integrand
      (fun x=>if pselect (ball r x) then NV (K x) else 0)) a%:E /\ a<e.
Proof.
move=>hDim he hLocal.
pose C := @Build_smooth_compact_set R X N hN setT (ball 1)
  (fun _ _=>Logic.I) (@euclidean_norm_closed_ball_compact R m 0 1).
pose G x := if pselect (ball 1 x) then NV (K x) else 0.
have [b hb] := locally_integrable_vector_compact_norm hLocal C.
have hSum : is_measure_summable mu (real_total_integrand G) by exists b.
have [delta [hDelta hSmall]] := @measure_integral_absolute_continuity R X mu hm
  (real_total_integrand G) e hSum he.
pose v := @euclidean_closed_unit_volume R m.
have hv : 0<v := (@euclidean_closed_unit_volume_laws R m).2.
have hv1 : 0<v+1 by lra.
pose d := Num.min 1 (delta/(v+1)).
have hd : 0<d by rewrite /d lt_min ltr01 divr_gt0.
exists d; split=>// r hr hrd.
have hr1 : r<=1 by apply: (le_trans hrd); rewrite /d ge_min lexx.
have hrD : r<=delta/(v+1) by apply: (le_trans hrd); rewrite /d ge_min lexx orbT.
have hBallMeasure : (mu (ball r)<=delta%:E)%E.
  rewrite (@euclidean_norm_closed_ball_measure R m 0 r hr) lee_fin.
  have hPower : r^+m<=r.
    have hOnPositive j : r^+j.+1<=r.
      have hOne : r^+j<=1 := @exprn_ile1 R j r (ltW hr) hr1.
      have hScaled := ler_wpM2l (ltW hr) hOne.
      by rewrite mulr1 -exprS in hScaled.
    by rewrite -[m](prednK hDim); exact: hOnPositive.
  apply: le_trans (ler_wpM2l (ltW hv) hPower) _.
  have hMul : r*(v+1)<=delta by move: hrD; rewrite ler_pdivlMr.
  nra.
have hMeas := @euclidean_distribution_measure_borel R m (ball r)
  (closed_borel_set (@metric_closed_ball_closed R T 0 r)).
have [a [ha haSmall]] := hSmall (ball r) hMeas hBallMeasure.
exists a; split; last exact haSmall.
apply: (measure_integral_graph_equivalent _ ha)=>x y.
rewrite partial_function_zero_extension_graph real_total_integrand_graph.
case: (pselect (ball r x))=>hx.
- have hx1 : ball 1 x := le_trans hx hr1.
  have hG : G x = NV (K x) by rewrite /G; case: pselect=>// hNot; contradiction.
  split.
  + move=>[[hRx [z [hz <-]]]|[hNot _]]; last by exfalso; exact: hNot hx.
    move/real_total_integrand_graph: hz=>hz.
    by rewrite -hz abse_EFin hG (ger0_norm (real_seminorm_nonnegative hNV.1 _)).
  + move=>hy; left; split; first exact hx.
    exists (G x)%:E; split; first by apply/real_total_integrand_graph.
    by rewrite abse_EFin hG (ger0_norm (real_seminorm_nonnegative hNV.1 _)).
- split.
  + move=>[[hRx _]|[_ ->]]; first by exfalso; exact: hx hRx.
    reflexivity.
  + move=>hy; right; by split; last symmetry.
Qed.
End KernelSmallBall.
