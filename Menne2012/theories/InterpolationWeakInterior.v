(** Menne (2012), proof of Lemma 6.1, at zeta = 1.
    Pass the smooth mean-potential estimate to the weak
    gradient on a convex domain at positive distance from
    the boundary of the domain of regularisation. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume
  EuclideanLebesgueHaar EuclideanDistributionMeasureContext InnerMetric InnerNorm InnerConvex
  HilbertFormCompactness RealNormUP NormMetric NormRegularity NormDifferentialUP NormClassZeroTopology
  LocalUniquenessExample BorelFunctionUP BorelFunctionBasic TopologicalBorel BorelRegularMeasureUP
  RealMetricBackground MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  TotalScalarLpUP TotalScalarLpLattice TotalScalarLpFiniteSeminorm TotalScalarPairing TotalLoneSummability
  MeasureScalarL1Convergence FiniteMeasureBoundedNorm SummableRealFunctionUP RealPower FunctionLatticeSeminormUP.
From GT2001 Require Import MollificationLpRestriction LocalMollification WeakDerivative SobolevTraceGradientApproximation.
From Menne2012 Require Import InterpolationWeakRegularisation InterpolationInteriorConvex
  InterpolationMeanLone InterpolationWeakLimit InterpolationSmoothWeakMean.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationWeakInterior.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation Y := (real_norm_metric_space GX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation T := (real_norm_metric_space GS).
Local Notation S := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Local Notation L mu := (total_scalar_lp mu (1:R)%:E).
Local Notation N mu := (finite_total_scalar_lp_norm mu (1:R)%:E).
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
Variables (r dmax volume_V volume_A a : R).
Local Notation c := (dmax^+m/(m%:R*volume_A)).
Local Notation q := ((m%:R:R)/(m%:R-1)).
Local Notation K := (m%:R*euclidean_unit_ball_volume R m).

Local Lemma restriction_nested (B C : set X) : C `<=` B ->
  measure_restrict (measure_restrict Leb B) C = measure_restrict Leb C.
Proof.
move=> CB; apply: funext=> E; rewrite /measure_restrict setIA.
have -> : B `&` C=C by apply/seteqP; split=> x; [by move=> []|move=> Cx; split=> //; exact: CB].
by [].
Qed.

Lemma menne_6_1_lone_centred_superlevels (g : X -> R) (b t : R) :
  nu setT=volume_V%:E -> L nu g ->
  measure_measurable nu [set x : X | (t < `|g x-b|)%R].
Proof.
move=> area Lg.
have h := @finite_measure_constant_integral R X nu measure_nu volume_V b area.
have I_c : is_measure_integral nu (real_total_integrand (fun _ : X => b)) (b*volume_V)%R%:E.
  by apply: (measure_integral_graph_equivalent _ h)=> x z; rewrite real_total_integrand_graph.
have Lc : L nu (fun _ : X => b).
  apply: (@summable_real_total_lone R X nu measure_nu); by exists (b*volume_V).
have Le := @total_scalar_lp_subtract R X nu measure_nu (1:R)%:E g (fun _ => b) Lg Lc.
have I := @total_scalar_lone_absolute_integral R X nu measure_nu _ Le.
exact: (@real_total_absolute_error_superlevel_measurable R X nu g (fun _ => b) _ t I).
Qed.

Theorem menne_6_1_lone_weak_on_interior :
  (1 < m)%N -> 0 < r -> 0 < dmax -> 0 < volume_A ->
  measure_measurable Leb (U : set X) -> open V -> is_inner_convex V -> V `<=` core r ->
  measure_measurable Leb A -> A `<=` V -> (forall x y, V x -> V y -> NX (y-x) <= dmax) ->
  L mu u -> L mu f -> (forall x, 0 <= f x) -> (forall x, U x -> NX (W x) <= f x) ->
  (forall j, @has_weak_derivative R m U interior_U 1%N (gt_one_coordinate_multiindex j) u (w j)) ->
  average setT = volume_A%:E -> nu setT=volume_V%:E ->
  is_measure_integral average (real_total_integrand u) a%:E ->
  forall t : R, 0 < t ->
  (nu [set x | ((2*c)*t < `|u x-a/volume_A|)%R] <= (K*real_power (N mu f/t) q)%:E)%E.
Proof.
move=> dim r0 dmax0 vol_A0 measured_U open_V convex Vcore measured_A AV diameter
  Lu Lf f0 majorant weak area_A area_V mean t t0.
have VU : V `<=` U := subset_trans Vcore (@menne_6_1_interior_subset R m (U : set X) r (ltW r0)).
have measured_V : measure_measurable Leb V.
  exact: (@borel_regular_borel_measurable R X Leb measure_Leb
    (@euclidean_lebesgue_borel_regular R m) V (open_borel_set open_V)).
have restrict_U v : L mu v -> L nu v /\ N nu v <= N mu v.
  move=> Lv.
  have h := @gt_7_2_restriction_lp_bound R X mu measure_mu 1 (lexx 1) V (measure_restrict_measurable _ measured_V) v Lv.
  by rewrite (restriction_nested VU) in h.
have restrict_V v : L nu v -> L average v.
  move=> Lv.
  have h := (@gt_7_2_restriction_lp_bound R X nu measure_nu 1 (lexx 1) A
    (measure_restrict_measurable _ measured_A) v Lv).1.
  by rewrite (restriction_nested AV) in h.
have Lu_V := (restrict_U u Lu).1.
have V0 : 0 <= volume_V by have h := measure_nonnegative measure_nu setT; rewrite area_V lee_fin in h.
have [g [F [regularisations convergence]]] := @menne_6_1_lone_weak_regularisation R m U u f w interior_U
  measured_U Lu Lf f0 majorant weak.
pose threshold := (2*c)*t.
pose cost := K*real_power (N mu f/t) q.
apply: (@menne_6_1_weak_distribution_limit R X nu (fun x => u x-a/volume_A) threshold cost measure_nu).
- by move=> b; exact: (@menne_6_1_lone_centred_superlevels u (a/volume_A) b area_V Lu_V).
move=> e e0.
pose c0 := 1+volume_V/volume_A.
have c_positive : 0 < c0.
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
have Le_U := @total_scalar_lp_subtract R X mu measure_mu (1:R)%:E u (g h) Lu Lg_U.
have [_ error_V] := restrict_U (fun x => u x-g h x) Le_U.
have equal : N mu (fun x => u x-g h x) = N mu (fun x => g h x-u x).
  apply: EFin_inj; apply: (@measure_integral_unique R X mu).
  - exact: (@total_scalar_lone_absolute_integral R X mu measure_mu _ Le_U).
  have Lrev := @total_scalar_lp_subtract R X mu measure_mu (1:R)%:E (g h) u Lg_U Lu.
  have h_eq : (fun x => `|u x-g h x|) = (fun x => `|g h x-u x|) by apply: funext=> x; rewrite -[u x-g h x]opprB normrN.
  rewrite h_eq; exact: (@total_scalar_lone_absolute_integral R X mu measure_mu _ Lrev).
rewrite equal in error_V.
have [b b_int] := @total_lone_summable_real R X average measure_average (g h) (restrict_V _ Lg_V).
have [_ [Lerror error_cap]] := @menne_6_1_lone_mean_stability R X nu A u (g h) a b volume_A volume_V
  measure_nu (measure_restrict_measurable _ measured_A) vol_A0 V0
  ltac:(by rewrite (restriction_nested AV)) area_V Lu_V Lg_V
  ltac:(by rewrite (restriction_nested AV)) ltac:(by rewrite (restriction_nested AV)).
exists (fun x => g h x-b/volume_A), (N nu (fun x => (u x-a/volume_A)-(g h x-b/volume_A))).
split; first exact: (@menne_6_1_lone_centred_superlevels (g h) (b/volume_A) threshold area_V Lg_V).
split; first exact: (@total_scalar_lone_absolute_integral R X nu measure_nu _ Lerror).
split.
- apply: le_trans error_cap _.
  have h_le := @ler_wpM2l R c0 (ltW c_positive) _ _ (le_trans error_V (ltW close_U)).
  by rewrite [c0*(e/c0)]mulrC divfK ?gt_eqF in h_le.
have [g_smooth [F_smooth [LF [F_norm [some_bound some_D]]]]] := regularisations h h0.
have [bound_F bounded] := some_bound.
have [D [derivative bound_D]] := some_D.
have field_Borel : is_borel_function (fun x : X => (F h x:S)).
  apply: continuous_borel_function=> x.
  have c_y := @norm_class_zero_continuous_at R (R_n R m) R^o NX abs GX GS setT (F h) x
    (norm_class_continuous (F_smooth 0%N)) I.
  apply: (continuous_comp (@euclidean_distribution_inner_to_norm R m x)).
  exact: (continuous_comp c_y (@scalar_norm_to_line_continuous R (F h x))).
have [LF_V norm_F] := @gt_7_2_restriction_lp_bound R X Leb measure_Leb 1 (lexx 1) V measured_V (F h) LF.
have I_F := @total_scalar_lone_absolute_integral R X nu measure_nu (F h) LF_V.
have same : (fun x : X => `|F h x|) = F h.
  by apply: funext=> x; rewrite ger0_norm //; exact: (andP (bounded x)).1.
rewrite same in I_F.
have F0 := function_seminorm_nonnegative (@finite_total_scalar_lp_norm_laws R X nu measure_nu (1:R)%:E) LF_V.
have weak_point : V `<=` core h :=
  subset_trans Vcore (@menne_6_1_interior_nested R m (U : set X) h r (ltW below_r)).
have bound := @menne_6_1_smooth_weak_mean R m V A (g h) D (F h) dmax volume_V volume_A b (N nu (F h)) bound_F
  dim dmax0 vol_A0 open_V convex measured_A AV diameter derivative field_Borel
  (fun x => (andP (bounded x)).1) (fun x _ => (andP (bounded x)).2)
  (fun x z Vx => bound_D x (weak_point x Vx) z) area_A area_V b_int F0 I_F t t0.
apply: le_trans bound _; rewrite lee_fin.
have m0 := ltn_trans (ltn0Sn 0) dim.
have q0 : 0 < q by rewrite divr_gt0 ?subr_gt0 ?ltr0n ?ltr1n.
have K0 : 0 <= K by rewrite mulr_ge0 ?ler0n //; exact: ltW (euclidean_unit_ball_volumeE R m).2.
have enlarge : cost <= cost+e by rewrite lerDl ltW.
apply: le_trans _ enlarge.
apply: (@ler_wpM2l R K K0); apply: real_power_monotone=> //.
- exact: divr_ge0 F0 (ltW t0).
have invt0 : 0 <= t^-1 by rewrite invr_ge0; exact: ltW t0.
exact: (@ler_wpM2r R t^-1 invt0 _ _ (le_trans norm_F F_norm)).
Qed.

End InterpolationWeakInterior.
