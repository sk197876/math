(** Menne (2012), proof of Lemma 6.3, p. 38. Restore the
    subset mean and insert Hölder's volume factor in the scalar
    estimate on a convex patch when m > 2 and q = s = 2. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume
  InnerMetric InnerNorm InnerConvex HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralUniqueness MeasureIntegralAbsolute SummableRealFunctionUP PartialAbsolutePartsGraph MeasurableTotalBasic
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP TotalScalarPairing
  FiniteMeasureBoundedNorm TotalLoneSummability RealPower RealPowerDivision.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation PotentialLpHolder.
From Menne2012 Require Import InterpolationWeakStrongConvex InterpolationFiniteMeasureHolder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationScalarStrongPatch.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation Y := (real_norm_metric_space (inner_norm_real_norm IP)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Variables (U A : set X) (u f : X -> R) (w : 'I_m -> X -> R).
Hypothesis interior_U : forall x, U x -> norm_domain_interior NX (U : set Y) x.
Local Notation mu := (measure_restrict Leb U).
Local Notation avg := (measure_restrict Leb A).
Local Notation measure_mu := (measure_restrict_is_measure LM U).
Local Notation measure_avg := (measure_restrict_is_measure LM A).
Local Notation L mu p := (total_scalar_lp mu (p:R)%:E).
Local Notation N mu p := (finite_total_scalar_lp_norm mu (p:R)%:E).
Local Notation W w x := ([ffun j : 'I_m => w j x] : X).
Variables (p : R).
Local Notation q := ((m%:R-1)/(m%:R) : R).
Local Notation K := (real_power (euclidean_unit_ball_volume R m) q*(1-q)^-1).
Local Notation C := (2*K*(p/(p-1))).
Local Notation Gamma := (2*C/m%:R).

Theorem menne_6_3_ltwo_scalar_strong_patch (dmax volume_U volume_A a : R) :
  (2 < m)%N -> 1 < p -> p < 2 -> p^-1 = 1/2+(m%:R)^-1 ->
  0 < dmax -> 0 < volume_A -> 0 < volume_U -> open U -> is_inner_convex U ->
  measure_measurable Leb A -> A `<=` U -> (forall x y, U x -> U y -> NX (y-x) <= dmax) ->
  L mu 1 u -> L avg 1 u -> L mu 2 f -> (forall x, 0 <= f x) -> (forall x, U x -> NX (W w x) <= f x) ->
  (forall j, @has_weak_derivative R m (U : set Y) interior_U 1%N (gt_one_coordinate_multiindex j) u (w j)) ->
  avg setT = volume_A%:E -> mu setT=volume_U%:E -> is_measure_integral avg (real_total_integrand u) a%:E ->
  L mu 2 u /\ N mu 2 u <=
    (Gamma*dmax^+m/volume_A)*(real_power volume_U (p^-1-(2:R)^-1)*N mu 2 f) +
    (real_power volume_U (2:R)^-1/volume_A)*N avg 1 u.
Proof.
move=> dim p1 p2 exp dmax0 vol_A0 vol_U0 open_U convex measured_A AU diameter Lu LuA Lf2 f0 grad weak area_A area_U mean.
have one_two : (1:R) < 2 by rewrite ltr1n.
have Lf1 := (@menne_6_3_finite_measure_holder R X mu volume_U 1 2 f measure_mu vol_U0 area_U (lexx _) one_two Lf2).1.
have [Lfp fp_bound] := @menne_6_3_finite_measure_holder R X mu volume_U p 2 f measure_mu vol_U0 area_U (ltW p1) p2 Lf2.
pose h := a/volume_A.
pose dev x := u x-h.
pose mean_fn (_ : X) := h.
have [Ldev dev_bound] := @menne_6_1_ltwo_weak_on_convex R m U A u f w interior_U
  dmax volume_U volume_A a p dim p1 p2 exp dmax0 vol_A0 open_U convex measured_A AU diameter
  Lu Lf1 Lfp f0 grad weak area_A area_U mean.
have mean_bound : `|a| <= N avg 1 u.
  have [v [integral order]] := @measure_integral_absolute_bound R X avg measure_avg (real_total_integrand u) a%:E mean.
  have value : is_measure_integral avg (real_total_integrand (fun x => `|u x|)) v.
    apply: (measure_integral_graph_equivalent _ integral)=> x y.
    split.
    - move=> [z [hz <-]]; by rewrite real_total_integrand_graph -((real_total_integrand_graph u x z).1 hz) abse_EFin.
    move/real_total_integrand_graph=> hy; exists (u x)%:E; by split; [apply/real_total_integrand_graph|rewrite abse_EFin].
  have absolute := @total_scalar_lone_absolute_integral R X avg measure_avg u LuA.
  by move: order; rewrite (measure_integral_unique value absolute) abse_EFin lee_fin.
have power_value := @finite_measure_constant_integral R X mu measure_mu volume_U (real_power `|h| 2) area_U.
have int_power : is_measure_integral mu (real_total_integrand (fun x => real_power `|mean_fn x| 2))
    (real_power `|h| 2*volume_U)%:E.
  by apply: (measure_integral_graph_equivalent _ power_value)=> x z; rewrite real_total_integrand_graph.
have p_two : 1 <= (2:R) by rewrite ler1n.
have [Lmean mean_norm] := @gt_scalar_lp_of_power R X mu measure_mu 2 mean_fn _ p_two
  (mulr_ge0 (real_power_nonnegative _ _) (ltW vol_U0)) (measurable_total_constant measure_mu _) int_power.
have full := @total_scalar_lp_add R X mu measure_mu (2:R)%:E dev mean_fn Ldev Lmean.
have same : (fun x => dev x+mean_fn x)=u by apply: funext=> x; rewrite /dev /mean_fn subrK.
rewrite same in full; split; first exact full.
have triangle := function_seminorm_triangle (finite_total_scalar_lp_norm_laws measure_mu (2:R)%:E) Ldev Lmean.
rewrite same in triangle; apply: le_trans triangle _; apply: lerD.
- have algebra : 2*(dmax^+m/(m%:R*volume_A))*C=Gamma*dmax^+m/volume_A by rewrite invfM; ring.
  rewrite algebra in dev_bound.
  apply: le_trans dev_bound _.
  have m0 : (0:R) < m%:R by rewrite ltr0n; exact: ltn_trans (ltn_trans (ltnSn 0) (ltnSn 1)) dim.
  have gap_q : 0 < 1-q by rewrite subr_gt0 ltr_pdivrMr // mul1r ltrBlDl ltrDr ltr01.
  have K0 : 0 <= K by apply: mulr_ge0 (real_power_nonnegative _ _) _; rewrite invr_ge0 ltW.
  have p0 := lt_trans ltr01 p1.
  have ratio0 : 0 <= p/(p-1) by apply: divr_ge0 (ltW p0) _; rewrite subr_ge0 ltW.
  have C0 : 0 <= C := mulr_ge0 (mulr_ge0 (ler0n R 2) K0) ratio0.
  have Gamma0 : 0 <= Gamma := divr_ge0 (mulr_ge0 (ler0n R 2) C0) (ltW m0).
  have coefficient0 : 0 <= Gamma*dmax^+m/volume_A := divr_ge0
    (mulr_ge0 Gamma0 (exprn_ge0 _ (ltW dmax0))) (ltW vol_A0).
  exact: (ler_wpM2l coefficient0 fp_bound).
rewrite mean_norm (@real_power_product R (real_power `|h| 2) volume_U (2:R)^-1
  (real_power_nonnegative _ _) (ltW vol_U0)).
have two0 : 0 < (2:R) by rewrite ltr0n.
have inverse_A0 : 0 <= volume_A^-1 by rewrite invr_ge0 ltW.
rewrite (@real_power_root_cancel R `|h| 2 (normr_ge0 _) two0) /h normrM (ger0_norm inverse_A0).
have coefficient0 : 0 <= real_power volume_U (2:R)^-1/volume_A by exact: divr_ge0 (real_power_nonnegative _ _) (ltW vol_A0).
have equal : `|a|*volume_A^-1*real_power volume_U (2:R)^-1=(real_power volume_U (2:R)^-1/volume_A)*`|a| by ring.
by rewrite equal; exact: (@ler_wpM2l R _ coefficient0 _ _ mean_bound).
Qed.

End InterpolationScalarStrongPatch.
