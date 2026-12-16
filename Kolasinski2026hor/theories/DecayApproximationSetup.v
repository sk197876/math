(** Kolasiński, Lemma 9.10. Transfer the standing hypotheses
    of 9.2 to the open-ball restriction. This supplies the data
    for 8.2 and the mass bound on the thin cylinders in 8.2(s). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions
  reals ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom InnerMetric InnerNorm InnerNormInequalities
  MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MeasureUP MeasureBasic MeasureSupport
  MeasurePushforward MeasureDensity ContinuousRadonDensity MetricDensities PartialFunctionUP EuclideanBallVolume.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardLocalVarifoldOpenRestriction AllardCompactnessStatement AllardLocalIntegralDensity.
From Menne2010 Require Import ApproximationStatement MultilayerStatements.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import HeightCylinderGeometry Section8LemmaSetting Section8TiltMeasures DecaySetupScalars DecayCylinderBounds
  DecayOpenRestriction DecayApproximationSetting DecayCentredTilt DecayTiltCalibration.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayApproximationSetup.
Variables (R : realType) (k l Q : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation n := (k+l)%N.
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation Loc U := (@metric_subset R GB (pi @^-1` U)).
Local Notation B t := (@metric_closed_ball R (X n) (0%R:X n) t).
Local Notation O t := (@metric_open_ball R (X n) (0%R:X n) t).
Local Notation omega := (@euclidean_unit_ball_volume R k).
Local Notation Delta3 := (@mk2_9_2_small_scale_tilt_constant R k).
Variables (r delta gamma epsilon : R) (T : projection_grassmann R n k).
Variables (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Variables (U : set (X n)) (V : set (Loc U) -> \bar R).
Local Notation U' := (O (4*r)).
Local Notation W := (@allard_local_open_restrict R n k U U' V).
Local Notation mu := (local_varifold_weight V).
Local Notation nu := (local_varifold_weight W).
Local Notation C t h := (menne_cylinder T (0%R:X n) t h%:E).
Local Notation squared V := (mk2_squared_tilt T (allard_local_to_ambient V)).

Theorem mk2_9_10_restricted_approximation_setup :
  (2 <= k)%N -> (0 < l)%N -> (0 < Q)%N -> 0 < r -> 0 < delta < 1/2 ->
  0 < gamma -> 0 < epsilon -> epsilon/4 <= delta ->
  Delta3*epsilon <= ((4:R)^+k.+1)^-1*gamma ->
  mk2_8_2_projections T p q -> B (4*r) `<=` U -> is_local_integral_varifold V ->
  @allard_local_total_first_variation R n k U V U = 0%E ->
  partial_function_graph (metric_density k mu) (0:X n) (Q%:R)%:E ->
  (forall rho, 0 < rho <= 4*r -> (mu (B rho) <= ((Q%:R+1/2)*omega*rho^+k)%:E)%E) ->
  (mu (C r r) <= ((Q%:R+1-delta)*omega*r^+k)%:E)%E ->
  (forall z, B (4*r) z -> measure_support mu z ->
    N l (q z) <= (Num.min epsilon (1-2*delta)/4)*N n z) ->
  (squared V (B (4*r)) <= ((epsilon^+2/(8*k%:R))*omega*(2*r)^+k)%:E)%E ->
  (forall rho, 0 < rho <= 4*r ->
    (squared V (B rho) <= ((((2:R)^+k*2)^-1*epsilon^+2)*rho^+k)%:E)%E) ->
  mk2_8_2_data Q (2*Q%:R*(4:R)^+k) delta r r%:E T p q W /\
    mk2_8_2_centred gamma r T W /\
    mk2_8_2_height T W /\
    partial_function_graph (metric_density k nu) (0:X n) (Q%:R)%:E /\
    (forall z, measure_support nu z -> N l (q z) <= (1/4)*N n z) /\
    forall s, 0 < s <= r/2 -> ((Q%:R*omega*s^+k)%:E <= nu (C s (delta*s)))%E.
Proof.
move=> dim codim Q0 r0 /[dup] delta_range /andP[d0 d_half] gamma0 epsilon0 epsilon_delta
  delta3_bound frame B_U integral_V stationary_V density_V upper_ball upper_cylinder height_V outer_tilt inner_tilt.
have [integral_W [stationary_W [support_W [mass_agree [density_agree tilt_agree]]]]] :=
  @mk2_9_10_open_restriction R n k U V r B_U integral_V stationary_V.
have open_W := @metric_open_ball_open R (X n) 0 (4*r).
have k0 : (0 < k)%N := leq_trans (ltn0Sn 1) dim.
have r4_0 : 0 < 4*r by rewrite mulr_gt0 ?ltr0n.
have inv_four_pos : 0 < (4:R)^-1 by rewrite invr_gt0 ltr0n.
have zero_W : U' 0 by rewrite /metric_open_ball /mkset mdistxx.
have density_W := (density_agree _ _ zero_W).2 density_V.
have balls rho : rho < 4*r -> B rho `<=` U' by move=> small z near; exact: le_lt_trans near small.
have upper_W rho : 0 < rho <= 4*r ->
    (nu (B rho) <= ((Q%:R+1/2)*omega*rho^+k)%:E)%E.
  move=> radius_range; apply: le_trans _ (upper_ball rho radius_range).
  rewrite allard_local_open_restrict_weight.
  have inclusion : B rho `&` U' `<=` B rho by move=> z [].
  exact: (@measure_mono R (X n) mu (local_varifold_weight_is_measure integral_V.1) _ _ inclusion).
have projections := mk2_8_2_projections_menne frame.
have C_W : C r r `<=` U' := subset_trans (mk2_8_2_cylinder_U0 T r r%:E r0)
  (@mk2_9_7_cylinder_neighbourhood R k l T p q projections r r0).
have min_left : Num.min epsilon (1-2*delta) <= epsilon by rewrite ge_min lexx.
have min_right : Num.min epsilon (1-2*delta) <= 1-2*delta by rewrite ge_min lexx orbT.
have height_delta z : measure_support nu z -> N l (q z) <= ((1-2*delta)/4)*N n z.
  move=> hz; have [in_support near] := support_W z hz.
  exact: le_trans (height_V z near in_support)
    (ler_wpM2r (inner_norm_nonnegative (IP n) _) (ler_wpM2r (ltW inv_four_pos) min_right)).
have height_quarter z : measure_support nu z -> N l (q z) <= (1/4)*N n z.
  move=> hz; apply: le_trans (height_delta z hz) _.
  apply: (@ler_wpM2r R _ (inner_norm_nonnegative (IP n) _)).
  rewrite ler_pM2r ?invr_gt0 ?ltr0n //.
  lra.
have height_half : mk2_8_2_height T W.
  move=> z hz; have [_ normal _] := menne_projection_norms projections z.
  rewrite normal.
  apply: le_trans (height_quarter z hz) _.
  have quarter_half : (1/4:R) <= (2:R)^-1 by lra.
  have compare := @ler_wpM2r R (N n z) (inner_norm_nonnegative (IP n) z) _ _ quarter_half.
  by rewrite [(2:R)^-1*N n z]mulrC in compare.
have data := @mk2_9_10_data_from_stationary R k l Q r delta T p q U' W dim codim Q0 r0 delta_range
  frame open_W (@subset_refl _ U') integral_W stationary_W density_W
  (upper_W _ (andb_true_intro (conj r4_0 (lexx _))))
  (ltac:(by rewrite (mass_agree _ C_W))) (fun z hz _ => height_delta z hz).
have tilt_threshold rho : 0 < rho < 4*r ->
    let c := ((4:R)^+k.+1)^-1*gamma in
    (squared W (B rho) < ((c^+2/(2*k%:R))*(omega*rho^+k))%:E)%E.
  move=> /andP[rho0 rho4].
  pose c := ((4:R)^+k.+1)^-1*gamma.
  change (is_true ((squared W (B rho) < ((c^+2/(2*k%:R))*(omega*rho^+k))%:E)%E)).
  rewrite (tilt_agree T _ (balls rho rho4)).
  apply: (@mk2_9_10_squared_tilt_threshold R k r rho epsilon c _ k0 rho0 epsilon0 delta3_bound).
  - move=> _; apply: le_lt_trans (inner_tilt rho (andb_true_intro (conj rho0 (ltW rho4)))) _.
    rewrite lte_fin ltr_pM2r ?exprn_gt0 // -[ltRHS]mul1r ltr_pM2r ?exprn_gt0 //.
    rewrite invf_lt1 ?mulr_gt0 ?exprn_gt0 ?ltr0n //.
    have power1 : (1:R) <= (2:R)^+k by rewrite -natrX ler1n expn_gt0.
    have two_lt : (1:R) < 2 by rewrite ltr1n.
    have compare := @ler_wpM2r R 2 (ler0n R 2) _ _ power1.
    by rewrite mul1r in compare; exact: lt_le_trans two_lt compare.
  move=> rho_r.
  have measure_V := measure_pushforward_is_measure set_val integral_V.1.1.
  have measure_squared : is_measure (squared V).
    apply: (@measure_pushforward_is_measure R GB (X n) pi).
    exact: (@measure_with_density_is_measure R GB _ measure_V _
      (@continuous_radon_density_nonnegative R GB _ measure_V (mk2_squared_tilt_weight T) (fun z => sqr_ge0 _))).
  apply: le_trans (le_trans (measure_mono measure_squared (fun z near => le_trans near (ltW rho4))) outer_tilt) _.
  rewrite lee_fin.
  have omega0 := (@euclidean_unit_ball_volumeE R k).2.
  have divisor0 : (0:R) <= 8*k%:R by rewrite mulr_ge0 ?ler0n.
  have factor0 : 0 <= (epsilon^+2/(8*k%:R))*omega :=
    mulr_ge0 (divr_ge0 (sqr_ge0 epsilon) divisor0) (ltW omega0).
  have scale : (2:R)^+k*epsilon^+2*omega*rho^+k/(8*k%:R) = (epsilon^+2/(8*k%:R))*omega*(2*rho)^+k.
    by rewrite [(2*rho)^+k]exprMn; ring.
  rewrite scale.
  exact: (@ler_wpM2l R _ factor0 _ _ (lerXn2r k (mulr_ge0 (ler0n R 2) (ltW r0))
    (mulr_ge0 (ler0n R 2) (ltW rho0)) (ler_wpM2l (ler0n R 2) rho_r))).
have included rho : 0 < rho < 4*r -> B rho `<=` U' by move=> /andP[_ small]; exact: balls rho small.
have upper rho : 0 < rho < 4*r -> (nu (B rho) <= ((Q%:R+1/2)*omega*rho^+k)%:E)%E.
  by move=> /andP[rho0 rho4]; apply: upper_W; rewrite rho0 ltW.
have centred := @mk2_9_10_centred_conditions R k l U' W T Q r gamma dim Q0 gamma0 open_W integral_W.1
  stationary_W density_W included upper tilt_threshold.
split=> //; split=> //; split=> //; split=> //; split=> // s /andP[s0 sr].
have sr4 : s < 4*r by apply: le_lt_trans sr _; lra.
apply: (@mk2_9_10_thin_cylinder_mass R k l Q delta T p q U' W s s0 (ltW d0) open_W
  (balls s sr4) frame integral_W.1 stationary_W density_W).
move=> z _ hz; have [support_z near] := support_W z hz.
apply: le_trans (height_V z near support_z) _.
apply: (@ler_wpM2r R _ (inner_norm_nonnegative (IP n) _)).
exact: le_trans (ler_wpM2r (ltW inv_four_pos) min_left) epsilon_delta.
Qed.

Lemma mk2_9_7_closed_cylinder_enclosing_ball (s : R) :
  @mk2_closed_cylinder R n k T (0%R:X n) s s `<=` B (2*s).
Proof.
move=> z [along across].
rewrite subr0 in along across.
pose projection := (set_val T : Hom (E n) (E n)).
have normal : N n (z-projection z) <= s.
  by move: across; rewrite hom_addE hom_of_linearE.
have sum : projection z+(z-projection z) = z by rewrite addrC subrK.
rewrite /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN -{1}sum.
apply: le_trans (inner_norm_triangle (IP n) _ _) _.
have twice : 2*s = s+s by ring.
by rewrite twice; exact: lerD along normal.
Qed.

(** In 9.10, the stationary term Xi on the cylinder of radius
    6rho is bounded by the squared tilt on the ball of radius
    12rho. The factor in 9.2(10) compensates for doubling the radius. *)
Theorem mk2_9_10_restricted_Xi_bound (rho : R) :
  (2 <= k)%N -> 0 < r -> 0 < epsilon -> 0 < rho <= r/8 ->
  B (4*r) `<=` U -> is_local_integral_varifold V ->
  @allard_local_total_first_variation R n k U V U = 0%E ->
  (forall t, 0 < t <= 4*r ->
    (squared V (B t) <= ((((2:R)^+k*2)^-1*epsilon^+2)*t^+k)%:E)%E) ->
  (mk2_8_2_Xi T W (2*rho) <= (epsilon^+2*(6*rho)^+k)%:E)%E.
Proof.
move=> dim r0 epsilon0 /andP[rho0 rho_r] B_U integral_V stationary upper.
have [integral_W [stationary_W [_ [_ [_ tilt_agree]]]]] :=
  @mk2_9_10_open_restriction R n k U V r B_U integral_V stationary.
pose D t := @mk2_closed_cylinder R n k T (0:X n) t t.
have comparison : D (6*rho) `<=` B (12*rho).
  have scale : 12*rho = 2*(6*rho) by ring.
  by rewrite scale; exact: mk2_9_7_closed_cylinder_enclosing_ball.
have r12_0 : 0 < 12*rho by rewrite mulr_gt0 ?ltr0n.
have r12_small : 12*rho < 4*r by lra.
have ball_W : B (12*rho) `<=` U' by move=> z near; exact: le_lt_trans near r12_small.
have D_W := subset_trans comparison ball_W.
have scale6 : 3*(2*rho) = 6*rho by ring.
have Xi_bound := @mk2_9_10_stationary_Xi_le_cylinder_tilt R k l U' W T (2*rho) (6*rho)
  dim integral_W.1 stationary_W (ltac:(by rewrite scale6)) (ltac:(by rewrite scale6)).
rewrite setIidr // (tilt_agree T _ D_W) in Xi_bound.
have measure_V := measure_pushforward_is_measure set_val integral_V.1.1.
have measure_squared : is_measure (squared V).
  apply: (@measure_pushforward_is_measure R GB (X n) pi).
  exact: (@measure_with_density_is_measure R GB _ measure_V _
    (@continuous_radon_density_nonnegative R GB _ measure_V (mk2_squared_tilt_weight T) (fun z => sqr_ge0 _))).
apply: le_trans (le_trans Xi_bound (measure_mono measure_squared comparison)) _.
apply: le_trans (upper _ (andb_true_intro (conj r12_0 (ltW r12_small)))) _.
rewrite lee_fin.
have p0 : 0 < (2:R)^+k := exprn_gt0 k (ltr0n R 2).
have factor : 12*rho = 2*(6*rho) by ring.
have simplify : (((2:R)^+k*2)^-1*epsilon^+2)*(12*rho)^+k = (epsilon^+2*(6*rho)^+k)/2.
  rewrite factor exprMn; field; by rewrite ?mulf_eq0 ?pnatr_eq0 ?(gt_eqF p0).
rewrite simplify.
have nonnegative : 0 <= epsilon^+2*(6*rho)^+k by rewrite mulr_ge0 ?sqr_ge0 ?exprn_ge0 ?mulr_ge0 ?ler0n ?ltW.
lra.
Qed.

End DecayApproximationSetup.
