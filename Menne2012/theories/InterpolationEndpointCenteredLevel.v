(** Menne (2012), proof of Lemma 6.1 at zeta = 1.
    The weak estimate selects a truncation level for which at
    least half of the convex domain lies below the cutoff. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanBallVolume InnerMetric InnerNorm InnerConvex HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  EuclideanLebesgueBoxes TopologicalBorel MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction MeasureIntegralUP
  MeasureSplit MeasurableRestrictionTransfer SummableRealFunctionUP TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP
  RealPower RealPowerDivision RealPowerContinuity.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Menne2012 Require Import InterpolationWeakConvex InterpolationWeakInterior.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationEndpointCenteredLevel.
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
Local Notation L := (total_scalar_lp mu (1:R)%:E).
Local Notation N := (finite_total_scalar_lp_norm mu (1:R)%:E).
Local Notation W x := ([ffun j : 'I_m => w j x] : X).
Variables (dmax volume_U volume_A a : R).
Local Notation c := (dmax^+m/(m%:R*volume_A)).
Local Notation q := ((m%:R:R)/(m%:R-1)).
Local Notation K := (m%:R*euclidean_unit_ball_volume R m).
Local Notation h := (a/volume_A).
Local Notation upper d := [set x : X | (d < `|u x-h|)%R].
Local Notation lower d := (U `\` upper d).

Theorem menne_6_1_lone_centered_level (e : R) :
  (1 < m)%N -> 0 < dmax -> 0 < volume_A -> 0 < volume_U -> 0 < e -> open U -> is_inner_convex U ->
  measure_measurable Leb A -> A `<=` U -> (forall x y, U x -> U y -> NX (y-x) <= dmax) ->
  L u -> L f -> (forall x, 0 <= f x) -> (forall x, U x -> NX (W x) <= f x) ->
  (forall j, @has_weak_derivative R m (U : set Y) interior_U 1%N (gt_one_coordinate_multiindex j) u (w j)) ->
  avg setT = volume_A%:E -> mu setT=volume_U%:E -> is_measure_integral avg (real_total_integrand u) a%:E ->
  let d := (4*c)*(N f+e)*real_power (2*K/volume_U) q^-1 in
  exists v : R, 0 < d /\ measure_measurable Leb (lower d) /\ Leb (lower d)=v%:E /\
    volume_U/2 <= v /\ d*real_power volume_U q^-1 = (4*c)*(N f+e)*real_power (2*K) q^-1.
Proof.
move=> dim dmax0 vol_A0 vol_U0 e0 open_U convex measured_A AU diameter Lu Lf f0 majorant weak area_A area_U mean d.
have m1 : (1:R) < m%:R by rewrite ltr1n.
have m0 := lt_trans ltr01 m1.
have denom : 0 < (m%:R:R)-1 by rewrite subr_gt0.
have q0 : 0 < q := divr_gt0 m0 denom.
have c0 : 0 < c by rewrite divr_gt0 ?mulr_gt0 ?exprn_gt0.
have K0 : 0 < K := mulr_gt0 m0 (euclidean_unit_ball_volumeE R m).2.
have N0 := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws measure_mu (1:R)%:E) Lf.
have N_e0 : 0 < N f+e.
  apply: lt_le_trans e0 _.
  by have := lerD N0 (lexx e); rewrite add0r.
have scale0 : 0 < 2*K/volume_U := divr_gt0 (mulr_gt0 (ltr0n R 2) K0) vol_U0.
pose t := (N f+e)*real_power (2*K/volume_U) q^-1.
have power0 := real_power_strictly_positive q^-1 scale0.
have t0 : 0 < t := mulr_gt0 N_e0 power0.
have d0 : 0 < d.
  rewrite /d -mulrA -/t; exact: mulr_gt0 (mulr_gt0 (ltr0n R 4) c0) t0.
have cancel : d*real_power volume_U q^-1 = (4*c)*(N f+e)*real_power (2*K) q^-1.
  rewrite /d -mulrA -real_power_product ?ltW //.
  by rewrite divfK ?gt_eqF.
have hWeak := @menne_6_1_lone_weak_on_convex R m U A u f w interior_U dmax volume_U volume_A a
  dim dmax0 vol_A0 open_U convex measured_A AU diameter Lu Lf f0 majorant weak area_A area_U mean t t0.
have same : (4*c)*t=d by rewrite /t /d mulrA.
rewrite same in hWeak.
have ratio : N f/t <= (real_power (2*K/volume_U) q^-1)^-1.
  have normalized : N f/(N f+e) <= 1 by rewrite ler_pdivrMr // mul1r lerDl ltW.
  have inverse0 : 0 <= (real_power (2*K/volume_U) q^-1)^-1 by rewrite invr_ge0 ltW.
  have h := @ler_wpM2r R (real_power (2*K/volume_U) q^-1)^-1
    inverse0 _ _ normalized.
  have regroup : N f/t = (N f/(N f+e))*(real_power (2*K/volume_U) q^-1)^-1.
    by rewrite /t; field; rewrite ?gt_eqF.
  by rewrite regroup; rewrite mul1r in h.
have K_times : K*real_power (N f/t) q <= volume_U/2.
  have f_nonnegative := divr_ge0 N0 (ltW t0).
  have order := real_power_monotone f_nonnegative ratio q0.
  apply: le_trans (@ler_wpM2l R K (ltW K0) _ _ order) _.
  have inv_scale0 : 0 <= (2*K/volume_U)^-1 by rewrite invr_ge0 ltW.
  rewrite -(real_power_inverse_base _ scale0) (@real_power_inverse_power R _ q inv_scale0 q0).
  have equal : K*(2*K/volume_U)^-1 = volume_U/2.
    have nonzero : K!=0 by rewrite gt_eqF.
    have inverse : (2*K/volume_U)^-1 = volume_U/(2*K) by rewrite invfM invrK mulrC.
    have cancel_K : K*(2*K)^-1 = (2:R)^-1.
      by rewrite invfM mulrCA (mulfV nonzero) mulr1.
    by rewrite inverse mulrCA cancel_K.
  by rewrite equal.
have V_mass : Leb U = volume_U%:E by move: area_U; rewrite /measure_restrict setIT.
have measured_U : measure_measurable Leb U := euclidean_borel_measurable (open_borel_set open_U).
have good_m : measure_measurable Leb (U `&` upper d).
  rewrite setIC; apply: (measurable_restriction_intersection_transfer measure_Leb measured_U).
  exact: (@menne_6_1_lone_centred_superlevels R m U volume_U u h d area_U Lu).
have bad_m : measure_measurable Leb (lower d).
  have equal : lower d= U `\` (U `&` upper d).
    apply/seteqP; split=> x [Ux hx]; split=> //.
    - by move=> [_ ax]; exact: hx ax.
    by move=> ax; apply: hx; split.
  rewrite equal.
  exact: (@measure_measurable_difference R X Leb measure_Leb _ _ measured_U good_m).
have finite : Leb (lower d) \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_Leb _)).
  have sublevel_in_U : lower d `<=` U by move=> x [inside _].
  have bound := @measure_mono R X Leb measure_Leb (lower d) U sublevel_in_U.
  by apply: le_lt_trans bound _; rewrite V_mass ltry.
pose v := fine (Leb (lower d)).
have value : Leb (lower d)=v%:E := esym (fineK finite).
have decompose := good_m U.
have meet_eq : U `&` (U `&` upper d)=U `&` upper d by rewrite setIA setIid.
have diff_eq : U `\` (U `&` upper d)=lower d.
  apply/seteqP; split=> x [Ux hx]; split=> //.
  - by move=> high; apply: hx; split.
  by move=> [_ high]; apply: hx.
rewrite meet_eq diff_eq V_mass value in decompose.
have half : volume_U/2 <= v.
  have extended_cap : ((K*real_power (N f/t) q)%:E <= (volume_U/2)%:E)%E by rewrite lee_fin.
  have upper_mass := le_trans hWeak extended_cap.
  have order := leeD upper_mass (lexx v%:E).
  rewrite /measure_restrict -decompose -EFinD lee_fin in order.
  by move: order; rewrite {1}(splitr volume_U) lerD2l.
by exists v.
Qed.

End InterpolationEndpointCenteredLevel.
