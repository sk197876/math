(** Menne (2012), proof of Lemma 6.1 for a scalar weak
    derivative in dimension greater than two and output exponent
    two. Exhaust the convex domain while recovering the mean over
    the prescribed measurable averaging subset. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume
  EuclideanLebesgueBoxes InnerMetric InnerNorm InnerConvex HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP TopologicalBorel MeasureUP MeasureBasic MeasureRestriction MeasureRestrictionSupport
  MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure MeasureIntegralUP ExtendedRealReciprocalBounds
  MeasureIntegralGraphEquivalence RestrictedIntegralIdentity PartialFunctionUP PartialFunctionLimitUP
  TotalScalarLpUP TotalScalarLpLattice TotalScalarLpFiniteSeminorm TotalScalarLpLowerSemicontinuity
  SummableRealFunctionUP TotalLoneSummability FiniteMeasureBoundedNorm TotalScalarCutoff
  NormSequenceConvergence RealPower FunctionLatticeSeminormUP.
From GT2001 Require Import MollificationLpRestriction LocalMollification WeakDerivative SobolevTraceGradientApproximation.
From Menne2012 Require Import InterpolationWeakStrongInterior InterpolationInteriorConvex InterpolationInteriorMass
  InterpolationExhaustedMean.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationWeakStrongConvex.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation Y := (real_norm_metric_space (inner_norm_real_norm IP)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Local Notation L mu p := (total_scalar_lp mu (p:R)%:E).
Local Notation N mu p := (finite_total_scalar_lp_norm mu (p:R)%:E).
Variables (U A : set X) (u f : X -> R) (w : 'I_m -> X -> R).
Hypothesis interior_U : forall x, U x -> norm_domain_interior NX (U : set Y) x.
Local Notation core h := (@gt_7_3_interior_domain R m (U : set Y) h).
Local Notation recip j := ((j.+1%:R:R)^-1).
Local Notation V j := (core (recip j)).
Local Notation W x := ([ffun j : 'I_m => w j x] : X).
Local Notation mu := (measure_restrict Leb U).
Local Notation average := (measure_restrict Leb A).
Local Notation measure_mu := (measure_restrict_is_measure measure_Leb U).
Variables (dmax volume_U volume_A a p : R).
Local Notation c v := (dmax^+m/(m%:R*v)).
Local Notation q := ((m%:R-1)/(m%:R) : R).
Local Notation K := (real_power (euclidean_unit_ball_volume R m) q*(1-q)^-1).
Local Notation C := (2*K*(p/(p-1))).
Local Notation deviation b := (fun x : X => u x-b).

Theorem menne_6_1_ltwo_weak_on_convex :
  (2 < m)%N -> 1 < p -> p < 2 -> p^-1 = 1/2+(m%:R)^-1 ->
  0 < dmax -> 0 < volume_A -> open U -> is_inner_convex U ->
  measure_measurable Leb A -> A `<=` U -> (forall x y, U x -> U y -> NX (y-x) <= dmax) ->
  L mu 1 u -> L mu 1 f -> L mu p f -> (forall x, 0 <= f x) -> (forall x, U x -> NX (W x) <= f x) ->
  (forall j, @has_weak_derivative R m (U : set Y) interior_U 1%N (gt_one_coordinate_multiindex j) u (w j)) ->
  average setT = volume_A%:E -> mu setT=volume_U%:E ->
  is_measure_integral average (real_total_integrand u) a%:E ->
  L mu 2 (deviation (a/volume_A)) /\ N mu 2 (deviation (a/volume_A)) <= 2*c volume_A*C*N mu p f.
Proof.
move=> dim p1 p2 exp dmax0 vol_A0 open_U convex measured_A AU diameter Lu Lf Lp f0 majorant weak area_A area_U mean.
have measured_U : measure_measurable Leb U := euclidean_borel_measurable (open_borel_set open_U).
have recip0 j : 0 < recip j by rewrite invr_gt0 ltr0n.
have decreasing j k : (j <= k)%N -> recip k <= recip j.
  move=> jk.
  have j0 : 0 < (j.+1%:R:R) by rewrite ltr0n.
  have k0 : 0 < (k.+1%:R:R) by rewrite ltr0n.
  by rewrite (@lef_pV2 R _ _ k0 j0) ler_nat.
have VU j : V j `<=` U := @menne_6_1_interior_subset R m U (recip j) (ltW (recip0 j)).
have nested j k (jk : (j <= k)%N) : V j `<=` V k := @menne_6_1_interior_nested R m U _ _ (decreasing j k jk).
have open_V j := @menne_6_1_interior_open R m U (recip j).
have measured_V j : measure_measurable Leb (V j) := euclidean_borel_measurable (open_borel_set (open_V j)).
have Leb_A : Leb A=volume_A%:E by move: area_A; rewrite /measure_restrict setIT.
have Leb_U : Leb U=volume_U%:E by move: area_U; rewrite /measure_restrict setIT.
have restriction B (BU : B `<=` U) : measure_restrict mu B = measure_restrict Leb B.
  apply: funext=> E; rewrite /measure_restrict setIA.
  have -> : U `&` B=B by apply/seteqP; split=> x; [by move=> []|move=> Bx; split=> //; exact: BU].
  by [].
have Lu_A := (@gt_7_2_restriction_lp_bound R X mu measure_mu 1 (lexx 1) A
  (measure_restrict_measurable _ measured_A) u Lu).1.
rewrite (restriction A AU) in Lu_A.
have mean_A := (@restricted_integral_zero_extension_iff R X Leb measure_Leb A _ _ measured_A).1 mean.
have p0 := lt_trans ltr01 p1.
have m0 : (0:R) < m%:R by rewrite ltr0n; exact: ltn_trans (ltn_trans (ltnSn 0) (ltnSn 1)) dim.
have gap_q : 0 < 1-q by rewrite subr_gt0 ltr_pdivrMr // mul1r ltrBlDl ltrDr ltr01.
have K0 : 0 <= K by apply: mulr_ge0 (real_power_nonnegative _ _) _; rewrite invr_ge0 ltW.
have ratio0 : 0 <= p/(p-1) by apply: divr_ge0 (ltW p0) _; rewrite subr_ge0 ltW.
have C0 : 0 <= C := mulr_ge0 (mulr_ge0 (ler0n R 2) K0) ratio0.
have F0 := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws measure_mu p%:E) Lp.
pose target := 2*c volume_A*C*N mu p f.
have choices i : exists pair : nat*R, (i <= pair.1)%N /\ `|pair.2-a/volume_A| < recip i /\
    L (measure_restrict Leb (V pair.1)) 2 (deviation pair.2) /\
    N (measure_restrict Leb (V pair.1)) 2 (deviation pair.2) <= target.
  have [d [d0 average_close]] := @menne_6_1_mean_on_large_subset R X Leb u A volume_A a
    measure_Leb measured_A vol_A0 Leb_A Lu_A mean_A (recip i) (recip0 i).
  have [l [_ small_tail]] := @menne_6_1_interior_averaging_mass R m U A volume_A open_U measured_A AU Leb_A d d0.
  pose j := maxn i l.
  have ij : (i <= j)%N by rewrite leq_max leqnn.
  have lj : (l <= j)%N by rewrite leq_max leqnn orbT.
  pose F := A `&` V j.
  have measured_F := @measure_measurable_intersection R X Leb measure_Leb A (V j) measured_A (measured_V j).
  have tail : (Leb (A `\` F) <= d%:E)%E.
    apply: le_trans _ small_tail.
    apply: (@measure_mono R X Leb measure_Leb)=> x [Ax hx]; split=> // Vx.
    apply: hx; split=> //; exact: (@nested l j lj x Vx).
  have [v [b [v0 [v_half [volume_F [int_F close]]]]]] := average_close F measured_F (fun x hx => hx.1) tail.
  have Leb_V_finite : Leb (V j) \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative measure_Leb (V j))).
    apply: le_lt_trans (@measure_mono R X Leb measure_Leb (V j) U (VU j)) _.
    by rewrite Leb_U ltry.
  pose volume_V := fine (Leb (V j)).
  have area_V : measure_restrict Leb (V j) setT = volume_V%:E.
    by rewrite /measure_restrict setIT; exact: esym (fineK Leb_V_finite).
  have area_F : measure_restrict Leb F setT=v%:E by rewrite /measure_restrict setIT volume_F.
  have mean_F := (@restricted_integral_zero_extension_iff R X Leb measure_Leb F _ _ measured_F).2 int_F.
  have [membership bound] := @menne_6_1_ltwo_weak_on_interior R m (U : set Y) (V j) F u f w interior_U
    (recip j) dmax volume_V v b p dim p1 p2 exp (recip0 j) dmax0 v0 measured_U (open_V j)
    (@menne_6_1_interior_convex R m U (recip j) convex) (fun x h => h) measured_F
    (fun x hx => hx.2) (fun x y hx hy => diameter x y (VU j x hx) (VU j y hy))
    Lu Lf Lp f0 majorant weak area_F area_V mean_F.
  exists (j,(b/v)); split=> //; split=> //; split=> //.
  have coeff : c v <= 2*c volume_A.
    have mv0 : 0 < m%:R*v := mulr_gt0 m0 v0.
    have cap : m%:R*(volume_A/2) <= m%:R*v := ler_wpM2l (ltW m0) v_half.
    have lower0 : 0 < m%:R*(volume_A/2) := mulr_gt0 m0 (divr_gt0 vol_A0 (ltr0n R 2)).
    have scale : 2*c volume_A = c (volume_A/2) by rewrite !invfM invrK; ring.
    rewrite scale.
    apply: (@ler_wpM2l R (dmax^+m) (exprn_ge0 _ (ltW dmax0))).
    by rewrite (@lef_pV2 R _ _ mv0 lower0).
  exact: le_trans bound (ler_wpM2r F0 (ler_wpM2r C0 coeff)).
pose best i := sval (cid (choices i)).
have info i := svalP (cid (choices i)).
pose h i := total_scalar_cutoff (V (best i).1) (deviation (best i).2).
have lp_h i : L mu 2 (h i) /\ N mu 2 (h i) <= target.
  have h2 : 1 <= (2:R) by rewrite ler1n.
  have ext := @gt_7_2_zero_extension_lp_isometry R X mu measure_mu 2 h2 (V (best i).1)
    (measure_restrict_measurable _ (measured_V (best i).1)) (deviation (best i).2).
  rewrite (restriction _ (VU (best i).1)) in ext.
  have [member identity] := ext (info i).2.2.1.
  split; first exact: member.
  by rewrite /h identity; exact: (info i).2.2.2.
pose v := deviation (a/volume_A).
have L1v : L mu 1 v.
  have integral := @finite_measure_constant_integral R X mu measure_mu volume_U (a/volume_A) area_U.
  have Lc : L mu 1 (fun _ : X => a/volume_A).
    apply: (@summable_real_total_lone R X mu measure_mu); exists ((a/volume_A)*volume_U).
    by apply: (measure_integral_graph_equivalent _ integral)=> x z; rewrite real_total_integrand_graph.
  exact: (@total_scalar_lp_subtract R X mu measure_mu (1:R)%:E _ _ Lu Lc).
have conull_U : measure_almost_everywhere mu U.
  exact: (@measure_restrict_outside_null R X Leb measure_Leb U (~` U) (fun _ p => p)).
have almost : measure_almost_everywhere mu (partial_function_limit_locus
    (fun i => total_scalar_function (h i)) (total_scalar_function v)).
  apply: (measure_almost_everywhere_mono measure_mu _ conull_U)=> x Ux.
  exists (fun i => h i x),(v x); split; first by [].
  split; first by [].
  apply: (@norm_sequence_convergence_epsilon R R^o (fun y => `|y|)
    (scalar_absolute_value_norm R) (fun i => h i x) (v x)).2=> e e0.
  have H := Ux; rewrite -(@menne_6_1_interior_exhaustion R m U open_U) in H.
  have [j _ Vx] := H.
  have [k ke] := positive_reciprocal_nat_small e0.
  exists (maxn j k)=> i hi.
  have ji : (j <= i)%N by apply: leq_trans _ hi; rewrite leq_max leqnn.
  have ki : (k <= i)%N by apply: leq_trans _ hi; rewrite leq_max leqnn orbT.
  have in_domain : V (best i).1 x := nested _ _ (leq_trans ji (info i).1) _ Vx.
  change (`|h i x-v x| < e).
  rewrite /h (total_scalar_cutoff_on _ in_domain) /v.
  have eq_error : u x-(best i).2 - (u x-a/volume_A) = -((best i).2-a/volume_A) by ring.
  rewrite eq_error normrN.
  exact: lt_trans (info i).2.1 (le_lt_trans (decreasing k i ki) ke).
have p_two : (1 <= (2:R)%:E)%E by rewrite lee_fin ler1n.
have bound i : (total_scalar_lp_norm mu (2:R)%:E (h i) <= target%:E)%E.
  by rewrite -(finite_total_scalar_lp_norm_exact measure_mu (lp_h i).1) lee_fin; exact: (lp_h i).2.
have limit := @total_scalar_lp_limit_uniform_bound R X mu measure_mu (2:R)%:E
  h v target p_two (fun i => (lp_h i).1.2.1) L1v.2.1 almost bound.
have L2v : L mu 2 v.
  split=> //; split; first exact: L1v.2.1.
  split; last exact: L1v.2.2.2.
  exact: le_lt_trans limit (ltry _).
split=> //.
by rewrite -lee_fin (finite_total_scalar_lp_norm_exact measure_mu L2v).
Qed.

End InterpolationWeakStrongConvex.
