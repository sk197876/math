(** Menne (2012), proof of Lemma 6.1 at zeta = 1.
    Exhaust the open convex domain by interior convex domains
    and recover the original average and distribution bound. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume
  EuclideanLebesgueBoxes InnerMetric InnerNorm InnerConvex HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP TopologicalBorel MeasureUP MeasureBasic MeasureRestriction MeasureFiniteClosure
  MeasureIntegralUP MeasureContinuityBelow ExtendedRealOrderLimit ExtendedRealReciprocalBounds
  RestrictedIntegralIdentity TotalScalarLpUP TotalScalarLpFiniteSeminorm SummableRealFunctionUP RealPower.
From GT2001 Require Import MollificationLpRestriction LocalMollification WeakDerivative SobolevTraceGradientApproximation.
From Menne2012 Require Import InterpolationWeakInterior InterpolationInteriorConvex InterpolationInteriorMass
  InterpolationExhaustedMean.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationWeakConvex.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation Y := (real_norm_metric_space (inner_norm_real_norm IP)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Local Notation L mu := (total_scalar_lp mu (1:R)%:E).
Local Notation N mu := (finite_total_scalar_lp_norm mu (1:R)%:E).
Variables (U : set X) (A : set X) (u f : X -> R) (w : 'I_m -> X -> R).
Hypothesis interior_U : forall x, U x -> norm_domain_interior NX (U : set Y) x.
Local Notation core h := (@gt_7_3_interior_domain R m (U : set Y) h).
Local Notation recip j := ((j.+1%:R:R)^-1).
Local Notation V j := (core (recip j)).
Local Notation W x := ([ffun j : 'I_m => w j x] : X).
Local Notation mu := (measure_restrict Leb U).
Local Notation average := (measure_restrict Leb A).
Local Notation measure_mu := (measure_restrict_is_measure measure_Leb U).
Variables (dmax volume_U volume_A a : R).
Local Notation c := (dmax^+m/(m%:R*volume_A)).
Local Notation q := ((m%:R:R)/(m%:R-1)).
Local Notation K := (m%:R*euclidean_unit_ball_volume R m).

Theorem menne_6_1_lone_weak_on_convex :
  (1 < m)%N -> 0 < dmax -> 0 < volume_A -> open U -> is_inner_convex U ->
  measure_measurable Leb A -> A `<=` U -> (forall x y, U x -> U y -> NX (y-x) <= dmax) ->
  L mu u -> L mu f -> (forall x, 0 <= f x) -> (forall x, U x -> NX (W x) <= f x) ->
  (forall j, @has_weak_derivative R m (U : set Y) interior_U 1%N (gt_one_coordinate_multiindex j) u (w j)) ->
  average setT = volume_A%:E -> mu setT=volume_U%:E ->
  is_measure_integral average (real_total_integrand u) a%:E ->
  forall t : R, 0 < t ->
  (mu [set x | ((4*c)*t < `|u x-a/volume_A|)%R] <= (K*real_power (N mu f/t) q)%:E)%E.
Proof.
move=> dim dmax0 vol_A0 open_U convex measured_A AU diameter Lu Lf f0 majorant weak area_A area_U mean t t0.
have measured_U : measure_measurable Leb U := euclidean_borel_measurable (open_borel_set open_U).
have VU j : V j `<=` U.
  have j0 : 0 < recip j by rewrite invr_gt0 ltr0n.
  exact: (@menne_6_1_interior_subset R m U (recip j) (ltW j0)).
have nested j k : (j <= k)%N -> V j `<=` V k.
  move=> jk.
  have hr : recip k <= recip j by rewrite lef_pV2 ?posrE ?ltr0n // ler_nat.
  exact: (@menne_6_1_interior_nested R m U _ _ hr).
have measured_V j : measure_measurable Leb (V j).
  exact: euclidean_borel_measurable (open_borel_set (@menne_6_1_interior_open R m U (recip j))).
have Leb_A : Leb A=volume_A%:E by move: area_A; rewrite /measure_restrict setIT.
have Leb_U : Leb U=volume_U%:E by move: area_U; rewrite /measure_restrict setIT.
have same : measure_restrict mu A = average.
  apply: funext=> E; rewrite /measure_restrict setIA.
  have -> : U `&` A=A by apply/seteqP; split=> x; [by move=> []|move=> Ax; split=> //; exact: AU].
  by [].
have Lu_A := (@gt_7_2_restriction_lp_bound R X mu measure_mu 1 (lexx 1) A
  (measure_restrict_measurable _ measured_A) u Lu).1.
rewrite same in Lu_A.
have mean_A := (@restricted_integral_zero_extension_iff R X Leb measure_Leb A _ _ measured_A).1 mean.
pose threshold := (4*c)*t.
pose cost := K*real_power (N mu f/t) q.
pose level b := [set x : X | (b < `|u x-a/volume_A|)%R].
pose E j := V j `&` level (threshold+recip j).
have measured_E j : measure_measurable mu (E j).
  apply: (@measure_measurable_intersection R X mu measure_mu _ _
    (measure_restrict_measurable _ (measured_V j))).
  exact: (@menne_6_1_lone_centred_superlevels R m U volume_U u (a/volume_A) _ area_U Lu).
have increases j k : (j <= k)%N -> E j `<=` E k.
  move=> jk x [Vx hx]; split; first exact: (@nested j k jk x Vx).
  have h : recip k <= recip j by rewrite lef_pV2 ?posrE ?ltr0n // ler_nat.
  exact: le_lt_trans (lerD (lexx threshold) h) hx.
have estimate i : (mu (E i) <= cost%:E)%E.
  have e0 : 0 < recip i by rewrite invr_gt0 ltr0n.
  have [d [d0 average_close]] := @menne_6_1_mean_on_large_subset R X Leb u A volume_A a
    measure_Leb measured_A vol_A0 Leb_A Lu_A mean_A (recip i) e0.
  have [l [_ small_tail]] := @menne_6_1_interior_averaging_mass R m U A volume_A
    open_U measured_A AU Leb_A d d0.
  pose j := maxn i l.
  have ij : (i <= j)%N by rewrite leq_max leqnn.
  have lj : (l <= j)%N by rewrite leq_max leqnn orbT.
  pose F := A `&` V j.
  have measured_F := @measure_measurable_intersection R X Leb measure_Leb A (V j) measured_A (measured_V j).
  have tail : (Leb (A `\` F) <= d%:E)%E.
    apply: le_trans _ small_tail.
    apply: (@measure_mono R X Leb measure_Leb)=> x [Ax hx]; split=> // Vx.
    apply: hx; split=> //; exact: (@nested l j lj x Vx).
  have [v [b [v0 [v_half [volume_F [int_F close]]]]]] :=
    average_close F measured_F (fun x hx => hx.1) tail.
  have U_finite : (Leb U < +oo)%E by rewrite Leb_U ltry.
  have Leb_V_finite : Leb (V j) \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative measure_Leb (V j))).
    exact: le_lt_trans (@measure_mono R X Leb measure_Leb (V j) U (VU j)) U_finite.
  pose volV := fine (Leb (V j)).
  have area_V : measure_restrict Leb (V j) setT = volV%:E.
    by rewrite /measure_restrict setIT; exact: esym (fineK Leb_V_finite).
  have area_F : measure_restrict Leb F setT=v%:E by rewrite /measure_restrict setIT volume_F.
  have mean_F := (@restricted_integral_zero_extension_iff R X Leb measure_Leb F _ _ measured_F).2 int_F.
  have j0 : 0 < recip j by rewrite invr_gt0 ltr0n.
  have p := @menne_6_1_lone_weak_on_interior R m (U : set Y) (V j) F u f w interior_U
    (recip j) dmax volV v b dim j0 dmax0 v0 measured_U (@menne_6_1_interior_open R m U (recip j))
    (@menne_6_1_interior_convex R m U (recip j) convex) (fun x h => h) measured_F
    (fun x hx => hx.2) (fun x y hx hy => diameter x y (VU j x hx) (VU j y hy))
    Lu Lf f0 majorant weak area_F area_V mean_F t t0.
  have coeff : dmax^+m/(m%:R*v) <= 2*c.
    have m0 : (0:R) < m%:R by rewrite ltr0n; exact: ltn_trans (ltn0Sn 0) dim.
    have vm0 : 0 < m%:R*v := mulr_gt0 m0 v0.
    have cap : m%:R*(volume_A/2) <= m%:R*v := ler_wpM2l (ltW m0) v_half.
    have lower0 : 0 < m%:R*(volume_A/2) := mulr_gt0 m0 (divr_gt0 vol_A0 (ltr0n R 2)).
    have scale : 2*c = dmax^+m/(m%:R*(volume_A/2)).
      by rewrite !invfM invrK; ring.
    rewrite scale.
    apply: (@ler_wpM2l R (dmax^+m) (exprn_ge0 _ (ltW dmax0))).
    by rewrite (@lef_pV2 R _ _ vm0 lower0).
  apply: le_trans _ p.
  rewrite /measure_restrict.
  apply: (@measure_mono R X Leb measure_Leb)=> x [_ [Vx high]].
  split; first exact: (@nested i j ij x Vx).
  have triangle := ler_normD (u x-b/v) (b/v-a/volume_A).
  have equal : u x-b/v+(b/v-a/volume_A)=u x-a/volume_A by rewrite addrA subrK.
  rewrite equal in triangle.
  have above : threshold < `|u x-b/v|.
    rewrite -(ltrD2r (recip i)).
    exact: lt_le_trans high (le_trans triangle (lerD (lexx _) (ltW close))).
  have upper := @ler_wpM2r R t (ltW t0) _ _ (@ler_wpM2l R 2 (ler0n R 2) _ _ coeff).
  have regroup : 2*(2*c)*t=threshold by rewrite /threshold; ring.
  by rewrite regroup in upper; exact: le_lt_trans upper above.
have union_value : (\bigcup_j E j) = U `&` level threshold.
  apply/seteqP; split=> x.
  - move=> [j _ [Vx hx]]; split; first exact: VU j x Vx.
    apply: le_lt_trans _ hx; by rewrite lerDl invr_ge0 ler0n.
  move=> [Ux hx].
  have h := Ux; rewrite -(@menne_6_1_interior_exhaustion R m U open_U) in h.
  have [j _ Vx] := h.
  have positive : 0 < `|u x-a/volume_A| - threshold by rewrite subr_gt0.
  have [k hk] := positive_reciprocal_nat_small positive.
  pose i := maxn j k.
  have ji : (j <= i)%N by rewrite leq_max leqnn.
  have ki : (k <= i)%N by rewrite leq_max leqnn orbT.
  have hr : recip i <= recip k by rewrite lef_pV2 ?posrE ?ltr0n // ler_nat.
  exists i=> //; split; first exact: (@nested j i ji x Vx).
  by move: (le_lt_trans hr hk); rewrite ltrBrDl addrC.
have [_ lower] := @measure_continuity_below R X mu measure_mu E measured_E increases.
rewrite union_value in lower.
have eq : mu (U `&` level threshold)=mu (level threshold).
  by rewrite /measure_restrict setIA setIid.
rewrite eq in lower.
rewrite leNgt; apply/negP=> above.
have [i hi] := lower.1 _ above.
by move: (lt_le_trans (hi i (leqnn i)) (estimate i)); rewrite ltxx.
Qed.

End InterpolationWeakConvex.
