(** Kolasiński, Lemma 9.6. Choose one small scale for the centred
    setup, using the density, normal height and quadratic tilt at
    the good point. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm HilbertFormCompactness
  MetricClosedBalls MetricSubsetBackground MetricDensities MetricDensityNumericalBounds PositiveRadiusLimits PositiveRadiusLimitBounds
  PartialFunctionUP MeasureUP MeasureBasic MeasureSupport RadonMeasureUP RadonSupport MeasureAlmostUP FatouNullRestriction EuclideanBallVolume ExtendedRealBounds
  RealPower RealPowerNaturalHausdorff RealPowerContinuity RealNormUP MeasureApproximateTangentUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardCompactnessStatement AllardLocalIntegralDensity AllardLocalWeightRegularity AllardBesicovitchMeasures.
From Menne2010 Require Import ApproximationStatement MultilayerStatements.
From MK2 Require Import Section8LemmaSetting Section8TiltMeasures DecayCylinderBounds DecayTangentConeHeight.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayGoodPointScale.
Variables (R : realType) (m l Q : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variables (U : set (X n)) (V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R).
Variables (T : projection_grassmann R n m) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation mu := (local_varifold_weight V).
Local Notation B s := (@metric_closed_ball R (X n) (0%R:X n) s).
Local Notation C s := (menne_cylinder T (0%R:X n) s s%:E).
Local Notation tilt s := (mk2_squared_tilt T (allard_local_to_ambient V) (B s)).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation stratum := [set z : X n | partial_function_graph (metric_density m mu) z (Q%:R:R)%:E].

Theorem mk2_9_6_centered_setup_scale (epsilon D : R) :
  (0 < m)%N -> 0 < epsilon < 1/2 -> 0 < D -> B D `<=` U -> open U ->
  is_local_integral_varifold V -> @allard_local_total_first_variation R n m U V U = 0%E ->
  mk2_8_2_projections T p q -> stratum 0 ->
  (forall v, measure_approximate_tangent_cone (inner_norm_real_norm (IP n)) mu m (0%R:X n) v ->
    (set_val T : Hom (E n) (E n)) v = v) ->
  positive_radius_upper_limit (fun s => (tilt s / (s^+m)%:E)%E) = 0%E ->
  (forall e, 0 < e -> exists d, 0 < d /\ forall s, 0 < s < d -> (mu (B s `\` stratum) <= (e*s^+m)%:E)%E) ->
  exists r, 0 < r /\ B (4*r) `<=` U /\
    (forall s, 0 < s <= 4*r -> (mu (B s) <= ((Q%:R+1/2)*omega*s^+m)%:E)%E) /\
    (forall z, B (4*r) z -> measure_support mu z -> N l (q z) <= (Num.min epsilon (1-2*(1/16))/4)*N n z) /\
    (forall s, 0 < s <= r -> (mu (C s) <= ((Q%:R+1-1/16)*omega*s^+m)%:E)%E) /\
    (forall s, 0 < s <= r -> (mu (B (2*s) `\` stratum) <= ((epsilon/2)*s^+m)%:E)%E) /\
    (tilt (4*r) <= ((epsilon^+2/(8 * m%:R))*omega*(2*r)^+m)%:E)%E /\
    forall s, 0 < s <= 4*r -> (tilt s <= ((((2:R)^+m*2)^-1*epsilon^+2)*s^+m)%:E)%E.
Proof.
move=> dim /andP[eps0 eps_half] D0 inside open_U integral_V stationary frame density tangent tilt_limit density_small.
have projections := mk2_8_2_projections_menne frame.
have measure_mu := local_varifold_weight_is_measure integral_V.1.
have support_full : measure_almost_everywhere mu (measure_support mu) :=
  @allard_support_complement_null R n mu measure_mu.
pose c := (Q%:R+1/2:R).
pose b := (Q%:R+1-1/16:R).
have c0 : 0 < c.
  have half_pos : (0:R) < 1/2 by rewrite divr_gt0 ?ltr0n ?ltr01.
  apply: lt_le_trans half_pos _.
  by rewrite /c -{1}(add0r (1/2:R)) lerD2r ler0n.
have cb : c < b by rewrite /c /b; lra.
pose a := real_power (b/c) ((m%:R:R)^-1).
have m0 : (0:R) < m%:R by rewrite ltr0n.
have ratio1 : (1:R) < b/c by rewrite ltr_pdivlMr // mul1r.
have ratio0 := ltW (lt_trans ltr01 ratio1).
have a1 : 1 < a.
  have order := @real_power_strict_monotone R 1 (b/c) ((m%:R:R)^-1)
    ler01 ratio1 (ltac:(by rewrite invr_gt0)).
  by rewrite real_power_one_base in order.
have an : a^+m = b/c.
  by rewrite /a -real_power_natural_exponent ?real_power_nonnegative // real_power_inverse_power.
pose eta := Num.min (Num.min epsilon (1-2*(1/16))/4) (Num.min 1 (Num.sqrt ((a^+2-1)/2))).
have square_term0 : 0 < (a^+2-1)/2.
  apply: divr_gt0 _ (ltr0n R 2).
  rewrite subr_gt0.
  have order : (1:R)^+2 < a^+2 by rewrite (ltr_sqr (@ler01 R) (ltW (lt_trans ltr01 a1))).
  by move: order; rewrite expr1n.
have eta0 : 0 < eta.
  have flat0 : (0:R) < 1-2*(1/16) by lra.
  have cap0 : 0 < Num.min epsilon (1-2*(1/16))/4 by rewrite divr_gt0 ?ltr0n ?lt_min ?eps0 ?flat0.
  by rewrite /eta !lt_min ltr01 cap0 sqrtr_gt0 square_term0.
have eta1 : eta <= 1 by rewrite /eta !ge_min lexx !orbT.
have eta_cap : eta <= Num.min epsilon (1-2*(1/16))/4 by rewrite /eta ge_min lexx.
have eta_root : eta <= Num.sqrt ((a^+2-1)/2) by rewrite /eta !ge_min lexx !orbT.
pose scale := Num.sqrt (1+2*eta^+2).
have inside0 : 0 < 1+2*eta^+2.
  have nonneg := mulr_ge0 (ler0n R 2) (sqr_ge0 eta).
  lra.
have scale0 : 0 < scale by rewrite /scale sqrtr_gt0.
have scale2 : scale <= 2.
  rewrite -(ler_sqr (ltW scale0) (ler0n R 2)) /scale (sqr_sqrtr (ltW inside0)).
  have sq := lerXn2r 2 (ltW eta0) ler01 eta1.
  rewrite expr1n in sq; lra.
have scale_a : scale <= a.
  rewrite -(ler_sqr (ltW scale0) (ltW (lt_trans ltr01 a1))) /scale (sqr_sqrtr (ltW inside0)).
  have sq := lerXn2r 2 (ltW eta0) (sqrtr_ge0 _) eta_root.
  by rewrite (sqr_sqrtr (ltW square_term0)) in sq; lra.
have mass_coefficient : c*scale^+m <= b.
  have power := @lerXn2r R m scale a (ltW scale0) (ltW (lt_trans ltr01 a1)) scale_a.
  have compare := ler_wpM2l (ltW c0) power.
  by rewrite an mulrCA mulfV ?gt_eqF ?mulr1 in compare.
have density_cap : (upper_metric_density m mu (0%R:X n) < c%:E)%E.
  rewrite density.1 /c lte_fin ltrDl; by rewrite divr_gt0 ?ltr0n ?ltr01.
have [dm [dm0 small_mass]] := (positive_radius_upper_lt_iff _ _).1 density_cap.
have [dh [dh0 small_height]] := @mk2_9_6_stationary_support_height R m l U V T p q
  (0%R:X n) D eta open_U integral_V stationary projections D0 inside (andb_true_intro (conj eta0 eta1)) tangent.
pose small := Num.min ((((2:R)^+m*2)^-1)*epsilon^+2) ((epsilon^+2/(8 * m%:R))*omega*(1/2)^+m).
have small0 : 0 < small.
  have pow2 : 0 < (2:R)^+m*2 := mulr_gt0 (exprn_gt0 m (ltr0n R 2)) (ltr0n R 2).
  have eps2 : 0 < epsilon^+2 := exprn_gt0 2 eps0.
  have half0 : (0:R) < 1/2 by rewrite divr_gt0 ?ltr01 ?ltr0n.
  have inv0 : 0 < ((2:R)^+m*2)^-1 by rewrite invr_gt0.
  have inner0 := mulr_gt0 inv0 eps2.
  have outer0 := mulr_gt0 (mulr_gt0 (divr_gt0 eps2 (mulr_gt0 (ltr0n R 8) m0))
    (@euclidean_unit_ball_volumeE R m).2) (exprn_gt0 m half0).
  by rewrite /small lt_min inner0 outer0.
have tilt_cap : (positive_radius_upper_limit (fun s => (tilt s / (s^+m)%:E)%E) < small%:E)%E.
  by rewrite tilt_limit lte_fin.
have [dt [dt0 small_tilt]] := (positive_radius_upper_lt_iff _ _).1 tilt_cap.
pose e := epsilon/(2*(2:R)^+m).
have e0 : 0 < e by rewrite /e divr_gt0 ?mulr_gt0 ?exprn_gt0 ?ltr0n.
have [dd [dd0 small_stratum]] := density_small e e0.
pose r := Num.min D (Num.min dm (Num.min dh (Num.min dt dd)))/8.
have r0 : 0 < r by rewrite /r divr_gt0 ?ltr0n // !lt_min D0 dm0 dh0 dt0 dd0.
have local (s : R) : 0 < s <= 4*r -> s <= D /\ s < dm /\ s <= dh /\ s < dt /\ s < dd.
  move=> /andP[s0 sr].
  pose d := Num.min D (Num.min dm (Num.min dh (Num.min dt dd))).
  have d0 : 0 < d by rewrite /d !lt_min D0 dm0 dh0 dt0 dd0.
  have sd : s < d by apply: le_lt_trans sr _; rewrite /r -/d; lra.
  have /andP[sD /andP[sm /andP[sh /andP[st sj]]]] : (s < D) && ((s < dm) && ((s < dh) && ((s < dt) && (s < dd)))).
    by move: sd; rewrite /d !lt_min.
  repeat split=> //; exact: ltW.
have ball_in : B (4*r) `<=` U.
  have enough : 0 < 4*r <= 4*r.
    apply/andP; split; first exact: mulr_gt0 (ltr0n R 4) r0.
    exact: lexx.
  have cap := (local (4*r) enough).1.
  move=> z near; apply: inside.
  change (is_true (mdist (0%R:X n) z <= 4*r)) in near.
  exact (le_trans near cap).
have mass_at s : 0 < s <= 4*r -> (mu (B s) <= (c*omega*s^+m)%:E)%E.
  move=> /[dup] range /andP[s0 _].
  have h : 0 < s < dm by rewrite s0 (local s range).2.1.
  have cap := ltW (le_lt_trans (extended_real_sup_upper (ex_intro _ s (conj h erefl))) small_mass).
  by rewrite -mulrA; exact: metric_ball_density_value_bound s0 cap.
have height_at z : B (4*r) z -> measure_support mu z -> N l (q z) <= eta*N n z.
  move=> near supported; have norm_le : N n z <= 4*r by move: near; rewrite /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN.
  have q0 : q (0:E n) = 0 by rewrite -hom_as_linearE linear0.
  case: (eqVneq z 0)=> [->| nonzero]; first by rewrite q0 !inner_norm0 mulr0 lexx.
  have nz : 0 < N n z by rewrite inner_norm_gt0.
  have sz : 0 < N n z <= 4*r by rewrite nz norm_le.
  have ball_z : B (N n z) z by rewrite /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN lexx.
  have hn := small_height _ _ (andb_true_intro (conj nz (local _ sz).2.2.1)) supported ball_z.
  by rewrite subr0 in hn; exact: ltW hn.
have tilt_at s : 0 < s <= 4*r -> (tilt s <= (small*s^+m)%:E)%E.
  move=> /[dup] sr /andP[s0 _].
  have h : 0 < s < dt by rewrite s0 (local _ sr).2.2.2.1.
  have cap := ltW (le_lt_trans (extended_real_sup_upper (ex_intro _ s (conj h erefl))) small_tilt).
  have p0 := exprn_gt0 m s0.
  by move: cap; rewrite inver (gt_eqF p0) (lee_pdivrMr _ _ p0) -EFinM.
exists r; split=> //; split=> //; split; first exact mass_at.
split.
- move=> z near supported.
  have cap := @ler_wpM2r R (N n z) (inner_norm_nonnegative (IP n) z) _ _ eta_cap.
  exact (le_trans (height_at z near supported) cap).
split.
- move=> s /andP[s0 sr].
  have contained := @mk2_9_6_supported_cylinder_radius R m l T p q projections mu s eta s0 (ltW eta0).
  have cmp z : measure_support mu z -> N n z <= 2*s -> N l (q z) <= eta*N n z.
    move=> supported near; apply: height_at _ supported.
    rewrite /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN.
    apply: le_trans near _; lra.
  have bound := measure_mono measure_mu (contained cmp).
  have eq : mu (measure_support mu `&` C s) = mu (C s).
    by rewrite setIC; exact: (@measure_conull_intersection_value R (X n) mu measure_mu _ _ support_full).
  rewrite eq in bound.
  have srng : 0 < scale*s <= 4*r by rewrite mulr_gt0 //; apply: le_trans (ler_wpM2r (ltW s0) scale2) _; lra.
  apply: le_trans (le_trans bound (mass_at _ srng)) _.
  rewrite lee_fin exprMn.
  have rearrange : c*omega*(scale^+m*s^+m) = c*scale^+m*(omega*s^+m) by ring.
  rewrite rearrange -[leRHS]mulrA.
  have coefficient0 : 0 <= omega*s^+m := mulr_ge0 (ltW (@euclidean_unit_ball_volumeE R m).2) (exprn_ge0 m (ltW s0)).
  exact (@ler_wpM2r R (omega*s^+m) coefficient0 (c*scale^+m) b mass_coefficient).
split.
- move=> s /andP[s0 sr].
  have h : 0 < 2*s <= 4*r by rewrite mulr_gt0 ?ltr0n //; lra.
  have small_s : 0 < 2*s < dd by rewrite (andP h).1 (local _ h).2.2.2.2.
  have value : e*(2*s)^+m = (epsilon/2)*s^+m.
    have pow_ne : (2:R)^+m != 0 by rewrite gt_eqF ?exprn_gt0 ?ltr0n.
    rewrite /e exprMn; field.
    by rewrite ?mulf_eq0 ?pnatr_eq0 ?pow_ne.
  by rewrite -value; exact: small_stratum.
split.
- have h : 0 < 4*r <= 4*r.
    apply/andP; split; first exact: mulr_gt0 (ltr0n R 4) r0.
    exact: lexx.
  apply: le_trans (tilt_at _ h) _.
  rewrite lee_fin.
  have d_small : small <= (epsilon^+2/(8 * m%:R))*omega*(1/2)^+m by rewrite /small ge_min lexx orbT.
  have power0 : 0 <= (4*r)^+m := exprn_ge0 m (ltW (andP h).1).
  have compare := @ler_wpM2r R ((4*r)^+m) power0 _ _ d_small.
  have ex : (1/2:R)*(4*r) = 2*r by rewrite mulrCA; lra.
  have printed : (epsilon^+2/(8 * m%:R))*omega*(1/2)^+m*(4*r)^+m = (epsilon^+2/(8 * m%:R))*omega*(2*r)^+m.
    by rewrite -mulrA -exprMn ex.
  by rewrite printed in compare.
move=> s sr; apply: le_trans (tilt_at _ sr) _.
by rewrite lee_fin ler_wpM2r ?exprn_ge0 ?(ltW (andP sr).1) // /small ge_min lexx.
Qed.

End DecayGoodPointScale.
