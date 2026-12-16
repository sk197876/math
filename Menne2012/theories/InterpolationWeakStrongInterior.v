(** Menne (2012), proof of Lemma 6.1 for a scalar weak
    derivative in dimension greater than two and output exponent
    two. Pass the smooth estimate through regularisation on an
    interior convex domain. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume
  EuclideanLebesgueBoxes EuclideanDistributionMeasureContext InnerMetric InnerNorm InnerConvex
  HilbertFormCompactness RealNormUP NormMetric NormRegularity NormDifferentialUP NormClassZeroTopology LocalUniquenessExample
  BorelFunctionUP BorelFunctionBasic TopologicalBorel RealMetricBackground
  MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  TotalScalarLpUP TotalScalarLpLattice TotalScalarLpFiniteSeminorm TotalScalarPairing TotalLoneSummability
  FiniteMeasureBoundedNorm SummableRealFunctionUP RealPower FunctionLatticeSeminormUP ReciprocalSequenceLimits
  ExtendedRealOrderLimit.
From GT2001 Require Import MollificationLpRestriction LocalMollification WeakDerivative SobolevTraceGradientApproximation.
From Menne2012 Require Import InterpolationWeakLpRegularisation InterpolationInteriorConvex
  InterpolationMeanLone InterpolationStrongLoneLimit InterpolationSmoothStrongMean.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationWeakStrongInterior.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation Y := (real_norm_metric_space GX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation S := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Local Notation L mu p := (total_scalar_lp mu (p:R)%:E).
Local Notation N mu p := (finite_total_scalar_lp_norm mu (p:R)%:E).
Variables (U : set Y) (V A : set X) (u f : X -> R) (w : 'I_m -> X -> R).
Hypothesis interior_U : forall x, U x -> norm_domain_interior NX U x.
Local Notation core h := (@gt_7_3_interior_domain R m U h).
Local Notation W x := ([ffun j : 'I_m => w j x] : X).
Local Notation mu := (measure_restrict Leb (U : set X)).
Local Notation nu := (measure_restrict Leb V).
Local Notation average := (measure_restrict Leb A).
Local Notation measure_mu := (measure_restrict_is_measure measure_Leb (U : set X)).
Local Notation measure_nu := (measure_restrict_is_measure measure_Leb V).
Local Notation measure_average := (measure_restrict_is_measure measure_Leb A).
Variables (r dmax volume_V volume_A a p : R).
Local Notation c := (dmax^+m/(m%:R*volume_A)).
Local Notation q := ((m%:R-1)/(m%:R) : R).
Local Notation K := (real_power (euclidean_unit_ball_volume R m) q*(1-q)^-1).
Local Notation C := (2*K*(p/(p-1))).
Local Notation centred g b := (fun x : X => g x-b/volume_A).
Local Notation recip n := ((n.+1%:R:R)^-1).

Local Lemma restriction_nested (B D : set X) : D `<=` B ->
  measure_restrict (measure_restrict Leb B) D = measure_restrict Leb D.
Proof.
move=> DB; apply: funext=> E; rewrite /measure_restrict setIA.
have -> : B `&` D=D by apply/seteqP; split=> x; [by move=> []|move=> Dx; split=> //; exact: DB].
by [].
Qed.

Theorem menne_6_1_ltwo_weak_on_interior :
  (2 < m)%N -> 1 < p -> p < 2 -> p^-1 = 1/2+(m%:R)^-1 ->
  0 < r -> 0 < dmax -> 0 < volume_A ->
  measure_measurable Leb (U : set X) -> open V -> is_inner_convex V -> V `<=` core r ->
  measure_measurable Leb A -> A `<=` V -> (forall x y, V x -> V y -> NX (y-x) <= dmax) ->
  L mu 1 u -> L mu 1 f -> L mu p f -> (forall x, 0 <= f x) -> (forall x, U x -> NX (W x) <= f x) ->
  (forall j, @has_weak_derivative R m U interior_U 1%N (gt_one_coordinate_multiindex j) u (w j)) ->
  average setT = volume_A%:E -> nu setT=volume_V%:E ->
  is_measure_integral average (real_total_integrand u) a%:E ->
  L nu 2 (centred u a) /\ N nu 2 (centred u a) <= c*C*N mu p f.
Proof.
move=> dim p1 p2 exp r0 dmax0 vol_A0 measured_U open_V convex Vcore measured_A AV diameter
  Lu Lf Lp f0 majorant weak area_A area_V mean.
have VU : V `<=` U := subset_trans Vcore (@menne_6_1_interior_subset R m (U : set X) r (ltW r0)).
have measured_V : measure_measurable Leb V := euclidean_borel_measurable (open_borel_set open_V).
have restrict_U v : L mu 1 v -> L nu 1 v /\ N nu 1 v <= N mu 1 v.
  move=> Lv.
  have h := @gt_7_2_restriction_lp_bound R X mu measure_mu 1 (lexx 1) V (measure_restrict_measurable _ measured_V) v Lv.
  by rewrite (restriction_nested VU) in h.
have restrict_V v : L nu 1 v -> L average 1 v.
  move=> Lv.
  have h := (@gt_7_2_restriction_lp_bound R X nu measure_nu 1 (lexx 1) A
    (measure_restrict_measurable _ measured_A) v Lv).1.
  by rewrite (restriction_nested AV) in h.
have Lu_V := (restrict_U u Lu).1.
have V0 : 0 <= volume_V by have h := measure_nonnegative measure_nu setT; rewrite area_V lee_fin in h.
have [g [F [regularisations convergence]]] := @menne_6_1_lp_weak_regularisation R m U u f w interior_U p
  p1 measured_U Lu Lf Lp f0 majorant weak.
have dev_L1 b (v : X -> R) : L nu 1 v -> L nu 1 (centred v b).
  move=> Lv.
  have h := @finite_measure_constant_integral R X nu measure_nu volume_V (b/volume_A) area_V.
  have I_c : is_measure_integral nu (real_total_integrand (fun _ : X => b/volume_A)) (b/volume_A*volume_V)%:E.
    by apply: (measure_integral_graph_equivalent _ h)=> x z; rewrite real_total_integrand_graph.
  have Lc : L nu 1 (fun _ : X => b/volume_A).
    apply: (@summable_real_total_lone R X nu measure_nu); by exists (b/volume_A*volume_V).
  exact: (@total_scalar_lp_subtract R X nu measure_nu (1:R)%:E _ _ Lv Lc).
pose target := c*C*N mu p f.
have approximation e (e0 : 0 < e) : exists v : X -> R,
    L nu 1 v /\ N nu 1 (fun x => v x-centred u a x) <= e /\
    (total_scalar_lp_norm nu (2:R)%:E v <= target%:E)%E.
  pose c0 := 1+volume_V/volume_A.
  have c_pos : 0 < c0.
    have enlarge : 1 <= c0 by rewrite /c0 lerDl; exact: divr_ge0 V0 (ltW vol_A0).
    exact: lt_le_trans ltr01 enlarge.
  have accuracy : 0 < e/c0 by rewrite divr_gt0.
  have [delta [delta0 local]] := convergence (e/c0) accuracy.
  pose h := Num.min r delta/2.
  have h0 : 0 < h by rewrite /h divr_gt0 ?ltr0n ?lt_min ?r0.
  have half_lt : h < Num.min r delta.
    rewrite /h ltr_pdivrMr ?ltr0n //.
    by rewrite -[ltLHS]mulr1 ltr_pM2l ?ltr1n // lt_min r0 delta0.
  have below_r : h < r by apply: lt_le_trans half_lt _; rewrite ge_min lexx.
  have below_delta : h < delta by apply: lt_le_trans half_lt _; rewrite ge_min lexx orbT.
  have [Lg_U close_U] := local h h0 below_delta.
  have [Lg_V _] := restrict_U (g h) Lg_U.
  have Le_U := @total_scalar_lp_subtract R X mu measure_mu (1:R)%:E (g h) u Lg_U Lu.
  have [_ error_V] := restrict_U (fun x => g h x-u x) Le_U.
  have [b b_int] := @total_lone_summable_real R X average measure_average (g h) (restrict_V _ Lg_V).
  have [_ [_ error_cap]] := @menne_6_1_lone_mean_stability R X nu A (g h) u b a volume_A volume_V
    measure_nu (measure_restrict_measurable _ measured_A) vol_A0 V0
    ltac:(by rewrite (restriction_nested AV)) area_V Lg_V Lu_V
    ltac:(by rewrite (restriction_nested AV)) ltac:(by rewrite (restriction_nested AV)).
  exists (centred (g h) b); split; first exact: dev_L1.
  split.
  - apply: le_trans error_cap _.
    have h_le := @ler_wpM2l R c0 (ltW c_pos) _ _ (le_trans error_V (ltW close_U)).
    by rewrite [c0*(e/c0)]mulrC divfK ?gt_eqF in h_le.
  have [_ [F_smooth [LF [Fp [F_norm [[bound_F bounded] [D [derivative bound_D]]]]]]]] := regularisations h h0.
  have field_Borel : is_borel_function (fun x : X => (F h x:S)).
    apply: continuous_borel_function=> x.
    have c_y := @norm_class_zero_continuous_at R (R_n R m) R^o NX abs GX GS setT (F h) x
      (norm_class_continuous (F_smooth 0%N)) I.
    apply: (continuous_comp (@euclidean_distribution_inner_to_norm R m x)).
    exact: (continuous_comp c_y (@scalar_norm_to_line_continuous R (F h x))).
  have [LF_V _] := @gt_7_2_restriction_lp_bound R X Leb measure_Leb 1 (lexx 1) V measured_V (F h) LF.
  have [Fp_V norm_F] := @gt_7_2_restriction_lp_bound R X Leb measure_Leb p (ltW p1) V measured_V (F h) Fp.
  have weak_point : V `<=` core h := subset_trans Vcore (@menne_6_1_interior_nested R m (U : set X) h r (ltW below_r)).
  have [L2 H2] := @menne_6_1_smooth_strong_mean_norm R m V A (g h) D (F h) dmax volume_V volume_A b p bound_F
    dim p1 p2 exp dmax0 vol_A0 open_V convex measured_A AV diameter derivative field_Borel bounded
    (fun x z Vx => bound_D x (weak_point x Vx) z) area_A area_V b_int LF_V Fp_V.
  rewrite -(finite_total_scalar_lp_norm_exact measure_nu L2) lee_fin.
  have c_nonneg : 0 <= c by rewrite /c divr_ge0 ?exprn_ge0 ?mulr_ge0 ?ler0n ?ltW.
  have dm0 : (0:R) < m%:R by rewrite ltr0n; exact: ltn_trans (ltn_trans (ltnSn 0) (ltnSn 1)) dim.
  have q_gap : 0 < 1-q by rewrite subr_gt0 ltr_pdivrMr // mul1r ltrBlDl ltrDr ltr01.
  have K0 : 0 <= K by apply: mulr_ge0 (real_power_nonnegative _ _) _; rewrite invr_ge0 ltW.
  have ratio0 : 0 <= p/(p-1) by apply: divr_ge0 (ltW (lt_trans ltr01 p1)) _; rewrite subr_ge0 ltW.
  have C0 : 0 <= C := mulr_ge0 (mulr_ge0 (ler0n R 2) K0) ratio0.
  exact: le_trans H2 (ler_wpM2l (mulr_ge0 c_nonneg C0) (le_trans norm_F F_norm)).
pose witnesses n := constructive_indefinite_description (approximation (recip n) (ltac:(by rewrite invr_gt0 ltr0n))).
pose v n := sval (witnesses n).
have properties n := svalP (witnesses n).
have converges : extended_order_limit (fun n => (N nu 1 (fun x => v n x-centred u a x))%:E) 0%E.
  apply: reciprocal_natural_error_limit=> n.
  have Lerror := @total_scalar_lp_subtract R X nu measure_nu (1:R)%:E _ _ (properties n).1 (dev_L1 a u Lu_V).
  have positive := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws measure_nu (1:R)%:E) Lerror.
  by rewrite ger0_norm //; exact: (properties n).2.1.
exact (@menne_6_1_ltwo_bound_at_lone_limit R X nu v (centred u a) target measure_nu (dev_L1 a u Lu_V)
  (fun n => (properties n).1) converges (fun n => (properties n).2.2)).
Qed.

End InterpolationWeakStrongInterior.
