(** Menne (2012), Lemma 6.3 at zeta = xi = 1.
    Restore the subset mean after the strong scalar endpoint
    estimate on a convex patch. The constant term uses the
    absolute integral on the averaging subset. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume
  InnerMetric InnerNorm InnerConvex HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralUniqueness MeasureIntegralAbsolute SummableRealFunctionUP PartialAbsolutePartsGraph MeasurableTotalBasic
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP
  FiniteMeasureBoundedNorm TotalLoneSummability RealPower RealPowerContinuity.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation PotentialLpHolder.
From Menne2012 Require Import InterpolationEndpointCentered.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationEndpointPatch.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation Y := (real_norm_metric_space (inner_norm_real_norm IP)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Variables (U A : set X) (u f : X -> R) (w : 'I_m -> X -> R).
Hypothesis interior_U : forall x, U x -> norm_domain_interior NX (U : set Y) x.
Local Notation mu := (measure_restrict Leb U).
Local Notation avg := (measure_restrict Leb A).
Local Notation measure_mu := (measure_restrict_is_measure measure_Leb U).
Local Notation measure_avg := (measure_restrict_is_measure measure_Leb A).
Local Notation L p := (total_scalar_lp mu p%:E).
Local Notation N p := (finite_total_scalar_lp_norm mu p%:E).
Local Notation W w x := ([ffun j : 'I_m => w j x] : X).
Local Notation q := ((m%:R:R)/(m%:R-1)).
Local Notation K := (m%:R*euclidean_unit_ball_volume R m).
Local Notation Gamma := ((64*real_power K q^-1+4*real_power (2*K) q^-1)/m%:R).

Theorem menne_6_3_lone_scalar_patch (dmax volume_U volume_A a b M : R) :
  (1 < m)%N -> 0 < dmax -> 0 < volume_A -> 0 < volume_U -> 0 <= M -> open U -> is_inner_convex U ->
  measure_measurable Leb A -> A `<=` U -> (forall x y, U x -> U y -> NX (y-x) <= dmax) ->
  L 1 u -> L 1 f -> (forall x, `|u x| <= M) -> (forall x, 0 <= f x) -> (forall x, U x -> NX (W w x) <= f x) ->
  (forall j, @has_weak_derivative R m (U : set Y) interior_U 1%N (gt_one_coordinate_multiindex j) u (w j)) ->
  avg setT = volume_A%:E -> mu setT=volume_U%:E -> is_measure_integral avg (real_total_integrand u) a%:E ->
  is_measure_integral avg (real_total_integrand (fun x => `|u x|)) b%:E ->
  L q u /\ N q u <= Gamma*dmax^+m/volume_A*N 1 f + real_power volume_U q^-1/volume_A*b.
Proof.
move=> dim dmax0 vol_A0 vol_U0 M0 open_U convex measured_A AU diameter Lu Lf bound_u f0 grad weak area_A area_U mean absolute.
have m1 : (1:R) < m%:R by rewrite ltr1n.
have denom : 0 < (m%:R:R)-1 by rewrite subr_gt0.
have q1 : 1 <= q by rewrite ler_pdivlMr // mul1r lerBlDr lerDl ler01.
pose h := a/volume_A.
pose dev x := u x-h.
pose mean_fn (_ : X) := h.
have [Ldev dev_bound] := @menne_6_1_lone_strong_centered_bounded R m U A u f w interior_U
  dmax volume_U volume_A a M dim dmax0 vol_A0 vol_U0 M0 open_U convex measured_A AU diameter Lu Lf
  bound_u f0 grad weak area_A area_U mean.
have mean_bound : `|a| <= b.
  have [v [integral order]] := @measure_integral_absolute_bound R X avg measure_avg (real_total_integrand u) a%:E mean.
  have value : is_measure_integral avg (real_total_integrand (fun x => `|u x|)) v.
    apply: (measure_integral_graph_equivalent _ integral)=> x y.
    split.
    - move=> [z [hz <-]]; by rewrite real_total_integrand_graph -((real_total_integrand_graph u x z).1 hz) abse_EFin.
    move/real_total_integrand_graph=> hy; exists (u x)%:E; by split; [apply/real_total_integrand_graph|rewrite abse_EFin].
  by move: order; rewrite (measure_integral_unique value absolute) abse_EFin lee_fin.
have power_value := @finite_measure_constant_integral R X mu measure_mu volume_U (real_power `|h| q) area_U.
have int_power : is_measure_integral mu (real_total_integrand (fun x => real_power `|mean_fn x| q))
    (real_power `|h| q*volume_U)%:E.
  by apply: (measure_integral_graph_equivalent _ power_value)=> x z; rewrite real_total_integrand_graph.
have [Lmean mean_norm] := @gt_scalar_lp_of_power R X mu measure_mu q mean_fn _ q1
  (mulr_ge0 (real_power_nonnegative _ _) (ltW vol_U0)) (measurable_total_constant measure_mu _) int_power.
have full := @total_scalar_lp_add R X mu measure_mu q%:E dev mean_fn Ldev Lmean.
have same : (fun x => dev x+mean_fn x)=u by apply: funext=> x; rewrite /dev /mean_fn subrK.
rewrite same in full; split; first exact full.
have triangle := function_seminorm_triangle (finite_total_scalar_lp_norm_laws measure_mu q%:E) Ldev Lmean.
rewrite same in triangle; apply: le_trans triangle _; apply: lerD.
- have algebra : 64*(dmax^+m/(m%:R*volume_A))*real_power K q^-1+
      4*(dmax^+m/(m%:R*volume_A))*real_power (2*K) q^-1=Gamma*dmax^+m/volume_A.
    by rewrite invfM; ring.
  by rewrite -algebra; exact: dev_bound.
have q0 := lt_le_trans ltr01 q1.
rewrite mean_norm (@real_power_product R (real_power `|h| q) volume_U q^-1 (real_power_nonnegative _ _) (ltW vol_U0)).
rewrite (@real_power_root_cancel R `|h| q (normr_ge0 _) q0) /h normrM (ger0_norm (ltW (ltac:(by rewrite invr_gt0) : 0 < volume_A^-1))).
have coefficient0 : 0 <= real_power volume_U q^-1/volume_A by exact: divr_ge0 (real_power_nonnegative _ _) (ltW vol_A0).
have equal : `|a|*volume_A^-1*real_power volume_U q^-1=(real_power volume_U q^-1/volume_A)*`|a| by ring.
by rewrite equal; exact: (@ler_wpM2l R _ coefficient0 _ _ mean_bound).
Qed.

End InterpolationEndpointPatch.
