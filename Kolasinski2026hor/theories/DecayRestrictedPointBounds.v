(** Kolasiński, Lemma 9.7, for the open restriction in 9.2.
    Carry the mass, height and tilt bounds at the centre to the
    local varifold used for the Lipschitz approximation. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureSupport MetricDensities PartialFunctionUP MeasurePushforward EuclideanBallVolume ContinuousRadonDensity MeasureDensity.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardLocalIntegralDensity AllardLocalVarifoldOpenRestriction AllardCompactnessStatement AllardBesicovitchMeasures.
From Menne2010 Require Import ApproximationStatement MultilayerStatements.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting Section8TiltMeasures HeightCylinderGeometry
  DecayOpenRestriction DecayCylinderBounds DecayApproximationSetup DecayOpenBallTilt DecayStationaryMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayRestrictedPointBounds.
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
Variables (r epsilon : R).
Local Notation B t := (@metric_closed_ball R (X n) (0:X n) t).
Local Notation O := (@metric_open_ball R (X n) (0:X n) (4*r)).
Local Notation W := (@allard_local_open_restrict R n m U O V).
Local Notation mu := (local_varifold_weight V).
Local Notation nu := (local_varifold_weight W).
Local Notation C s t := (menne_cylinder T (0:X n) s t%:E).
Local Notation cyl s t := (@mk2_closed_cylinder R n m T (0:X n) s t).
Local Notation tilt A := (mk2_squared_tilt T (allard_local_to_ambient A)).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation stratum mu := ([set z : X n | partial_function_graph (metric_density m mu) z (Q%:R:R)%:E]).

Theorem mk2_9_7_restricted_point_bounds :
  (0 < m)%N -> (0 < Q)%N -> 0 < r -> 0 < epsilon < 1/2 -> B (4*r) `<=` U ->
  is_local_integral_varifold V -> @allard_local_total_first_variation R n m U V U = 0%E ->
  mk2_8_2_projections T p q ->
  (forall z, B (4*r) z -> measure_support mu z -> N l (q z) <= epsilon*N n z/4) ->
  (forall s, 0 < s <= 4*r -> (mu (B s) <= ((Q%:R+1/2)*omega*s^+m)%:E)%E) ->
  (forall s, 0 < s <= r -> (mu (B (2*s) `\` stratum mu) <= ((epsilon/2)*s^+m)%:E)%E) ->
  (tilt V (B (4*r)) <= ((epsilon^+2/(8 * m%:R))*omega*(2*r)^+m)%:E)%E ->
  (forall s, 0 < s <= 4*r -> (tilt V (B s) <= ((((2:R)^+m*2)^-1*epsilon^+2)*s^+m)%:E)%E) ->
  [ /\ (nu O < +oo)%E,
    (forall z, measure_support nu z -> N n z < 4*r -> N l (q z) <= epsilon*N n z/4),
    (forall s, 0 < s <= 2*r -> (tilt W (B s) <= ((((2:R)^+m*2)^-1*epsilon^+2)*s^+m)%:E)%E),
    (forall s, 0 < s <= r/8 -> (nu (cyl s r `\` stratum nu) <= (epsilon*s^+m)%:E)%E)
    & (forall s, 0 < s < r/4 -> (nu (cyl s s) <= (2*Q%:R*omega*(4*s)^+m)%:E)%E) /\
    measure_almost_everywhere nu [set z | C r r z ->
      (menne_local_tilt T W (@metric_open_ball R (X n) z (2*r)) <=
        epsilon%:E*nu (@metric_open_ball R (X n) z (2*r)))%E /\
      forall t, 0 < t < 2*r -> ((omega*t^+m)%:E <= nu (@metric_closed_ball R (X n) z t))%E] ].
Proof.
move=> m0 Q0 r0 /andP[eps0 eps_half] B_U integral_V stationary_V frame original_height mass density_error outer_tilt inner_tilt.
have [integral_W [stationary_W [support_W [weight_agrees [density_agrees tilt_agrees]]]]] :=
  @mk2_9_10_open_restriction R n m U V r B_U integral_V stationary_V.
have projections := mk2_8_2_projections_menne frame.
have measured_mu := local_varifold_weight_is_measure integral_V.1.
have measured_nu := local_varifold_weight_is_measure integral_W.1.
have open_O := @metric_open_ball_open R (X n) 0 (4*r).
have inside_ball s : s < 4*r -> B s `<=` O by move=> sr z zz; exact: le_lt_trans zz sr.
have four0 : 0 < 4*r by rewrite mulr_gt0 ?ltr0n.
have cmp2 : 2*r < 4*r by rewrite ltr_pM2r ?ltr_nat.
have O_B : O `<=` B (4*r) by move=> z near; exact: ltW near.
have fin : (nu O < +oo)%E.
  rewrite (weight_agrees _ (@subset_refl _ O)).
  apply: le_lt_trans (measure_mono measured_mu O_B) _.
  exact: le_lt_trans (mass _ (andb_true_intro (conj four0 (lexx _)))) (ltry _).
have small_cone z (support_z : measure_support nu z) : N l (q z) <= epsilon*N n z/4.
  have [supported included] := support_W _ support_z.
  exact: original_height z included supported.
have height z : measure_support mu z -> N n z <= 2*r -> N l (q z) <= (1/4)*N n z.
  move=> supported near.
  have radial : B (4*r) z.
    rewrite /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN.
    exact: le_trans near (ltW cmp2).
  apply: le_trans (original_height z radial supported) _.
  have half1 : (1/2:R) < 1 by lra.
  have cap := ltW (lt_trans eps_half half1).
  have norm0 := inner_norm_nonnegative (IP n) z.
  have compare := @ler_wpM2r R (N n z/4) (divr_ge0 norm0 (ler0n R 4)) _ _ cap.
  rewrite mul1r mulrA in compare.
  rewrite [leRHS]mulrC div1r.
  exact compare.
have cyl_eq u t : C u t = cyl u t.
  by apply/seteqP; split=> z; rewrite /menne_cylinder /mk2_closed_cylinder /mkset lee_fin
    (linB (hom_eval_linear _)) hom_of_linearE.
have ambient_s s : 0 < s <= r -> C s r `<=` O.
  move=> /andP[_ sr].
  apply: subset_trans _ (@mk2_9_7_cylinder_neighbourhood R m l T p q projections r r0).
  move=> z [along across]; exists z; first exact (conj (le_trans along sr) across).
  by rewrite /metric_open_ball /mkset mdistxx mulr_gt0 ?ltr0n.
have AE := @allard_support_complement_null R n nu measured_nu.
split=> //.
- by move=> z supported _; exact: small_cone.
- move=> s /andP[s0 sr].
  rewrite (tilt_agrees _ _ (inside_ball s (le_lt_trans sr cmp2))).
  exact: inner_tilt _ (andb_true_intro (conj s0 (le_trans sr (ltW cmp2)))).
- move=> s /andP[s0 sr].
  have sr0 : s <= r by apply: le_trans sr _; lra.
  have s_range : 0 < s <= r by rewrite s0 sr0.
  have eq : cyl s r `\` stratum nu = C s r `\` stratum mu.
    rewrite -cyl_eq; apply/seteqP; split=> z [on_cyl out]; split=> // hz.
    + exact: out ((density_agrees z (Q%:R:R)%:E (ambient_s s s_range z on_cyl)).2 hz).
    exact: out ((density_agrees z (Q%:R:R)%:E (ambient_s s s_range z on_cyl)).1 hz).
  have exc_inside : C s r `\` stratum mu `<=` O by move=> z [Cz _]; exact: ambient_s s s_range z Cz.
  rewrite eq (weight_agrees _ exc_inside).
  exact: ltW (@mk2_9_7_cylinder_density_exception R m l T p q projections mu r (stratum mu) s epsilon
    measured_mu s_range eps0 height (density_error s s_range)).
split.
- move=> s /andP[s0 sr].
  have four_s : 0 < 4*s <= 4*r by rewrite mulr_gt0 ?ltr0n ?ler_pM2l ?ltW //; lra.
  have bounded := @mk2_9_7_cylinder_mass_upper R m l T p q projections mu Q s
    measured_mu Q0 s0 (mass _ four_s).
  have enclosed : cyl s s `<=` O.
    have small2 : 2*s < 4*r by lra.
    move=> z near.
    exact (inside_ball (2*s) small2 z (@mk2_9_7_closed_cylinder_enclosing_ball R m l T s z near)).
  by rewrite (weight_agrees _ enclosed) -cyl_eq.
apply: (@measure_almost_everywhere_mono R (X n) nu measured_nu _ _ _ AE)=> z supported in_cylinder.
have [_ _ pythagoras] := menne_projection_norms projections z.
have [along across _] := menne_projection_norms projections z.
have [hp hq] : N m (p z) <= r /\ N l (q z) <= r.
  by move: in_cylinder; rewrite /menne_cylinder /mkset subr0 along across lee_fin.
have sq := lerD (lerXn2r 2 (inner_norm_nonnegative (IP m) _) (ltW r0) hp)
  (lerXn2r 2 (inner_norm_nonnegative (IP l) _) (ltW r0) hq).
have z_norm : N n z < 2*r.
  rewrite -pythagoras !expr2 in sq; nra.
have z_ball : forall t, t <= 2*r -> @metric_closed_ball R (X n) z t `<=` O.
  move=> t tr y near.
  have first := @metric_triangle R (X n) (0:X n) z y.
  have zl : mdist (0%R:X n) z < 2*r by rewrite inner_metric_distanceE sub0r inner_normN.
  have rad := le_trans near tr.
  have h := ltr_leD zl rad.
  have sum : (2:R)*r+2*r=4*r by ring.
  rewrite sum in h.
  exact (le_lt_trans first h).
pose Oz := @metric_open_ball R (X n) z (2*r).
have Oz_O : Oz `<=` O by move=> y near; exact: z_ball _ (lexx _) y (ltW near).
have measure_V := measure_pushforward_is_measure set_val integral_V.1.1.
have measure_tilt : is_measure (tilt V).
  apply: (@measure_pushforward_is_measure R GB (X n) pi).
  exact: (@measure_with_density_is_measure R GB _ measure_V _
    (@continuous_radon_density_nonnegative R GB _ measure_V (mk2_squared_tilt_weight T) (fun y => sqr_ge0 _))).
have outer_small : (tilt W Oz <= ((epsilon^+2/(8 * m%:R))*omega*(2*r)^+m)%:E)%E.
  rewrite (tilt_agrees _ _ Oz_O).
  exact: le_trans (measure_mono measure_tilt (subset_trans Oz_O O_B)) outer_tilt.
split.
- exact: (@mk2_9_7_uniform_open_ball_tilt R m l O W T z (2*r) epsilon m0
    (mulr_gt0 (ltr0n R 2) r0) eps0 open_O integral_W stationary_W (z_ball _ (lexx _)) supported outer_small).
move=> t /andP[t0 tr].
exact: (@mk2_9_6_support_ball_lower R n m O W z t open_O integral_W stationary_W supported t0 (z_ball _ (ltW tr))).
Qed.

End DecayRestrictedPointBounds.
