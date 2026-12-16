(** Kolasiński, Lemma 9.6, the cone in (11). The unit directions
    with a positive normal component avoid the approximate tangent
    plane. Apply Federer 3.2.16 to their positive directional hull. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions reals ereal topology ring lra.
From mathcomp Require Import num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom InnerMetric
  InnerNorm InnerNormInequalities InnerNormedTopology InnerNormalization HilbertFormCompactness
  UnitSphereSpace RealMetricBackground MetricSubsetBackground
  NormMetricContinuity NormMetricScaleContinuity MeasureUP MeasureBasic MeasureRestriction MeasureSupport
  MetricClosedBalls EuclideanBallVolume MetricDensities MetricDensityZero MetricDensityNumericalBounds
  MetricDensityZeroUnions PartialFunctionUP MeasureApproximateTangentUP CompactNontangentDirections.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardLocalIntegralDensity AllardCompactnessStatement.
From Menne2010 Require Import ApproximationStatement.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import DecayStationaryMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayTangentConeHeight.
Variables (R : realType) (k l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation n := (k+l)%N.
Local Notation hN := (inner_norm_real_norm (IP n)).
Local Notation B := (@metric_closed_ball R (X n)).
Local Notation omega := (euclidean_unit_ball_volume R k).
Variables (mu : set (X n) -> \bar R) (a : X n).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Hypothesis projections : menne_3_14_projections T p q.

Definition mk2_9_6_height_cone (c : R) : set (X n) :=
  [set z | (0 < N n (z-a)) /\ c * N n (z-a) <= N l (q (z-a))].

Theorem mk2_9_6_height_cone_density_zero (c : R) :
  is_measure mu -> 0 < c ->
  (forall v, measure_approximate_tangent_cone hN mu k a v -> (set_val T : Hom (E n) (E n)) v = v) ->
  partial_function_graph (metric_density k (measure_restrict mu (mk2_9_6_height_cone c))) a 0%E.
Proof.
move=> measure_mu c0 tangent.
pose high : set (X n) := [set v | c <= N l (q v)].
pose directions := @euclidean_unit_sphere_set R n `&` high.
have cont_height : continuous (fun v : X n => (N l (q v) : real_line_metric R)).
  apply: (@metric_fixed_lipschitz_continuous R (X n) (real_line_metric R) _ 1 ler01)=> v w.
  rewrite real_line_metric_distanceE inner_metric_distanceE mul1r.
  apply: le_trans (@real_norm_change_bound R (E l) (N l) (inner_norm_real_norm (IP l)) (q v) (q w)) _.
  have difference : q v-q w = q (v-w) by rewrite -!hom_as_linearE linearB.
  by rewrite difference; exact: (menne_projection_contract projections (v-w)).2.
have closed_high : closed high.
  exact: ((@continuous_closedP (X n) (real_line_metric R) _).1 cont_height _ (@closed_ge R c)).
have compact_directions : compact directions := compact_closedI (@euclidean_unit_sphere_compact R n) closed_high.
have outside v : directions v -> ~ measure_approximate_tangent_cone hN mu k a v.
  move=> [_ high_v] /tangent in_T.
  have [_ normal _] := menne_projection_norms projections v.
  have zero_height : N l (q v) = 0 by rewrite -normal in_T subrr inner_norm0.
  by move: high_v; rewrite /high /mkset zero_height leNgt c0.
have hull_zero := @compact_nontangent_direction_hull_zero_density R (E n) (N n) hN
  mu k a directions measure_mu compact_directions outside.
apply: (@metric_restricted_density_zero_subset R (X n) k mu _ _ a measure_mu _ hull_zero).
move=> z [norm0 vertical].
pose v := z-a.
have nonzero_v : v != 0 by rewrite -(@inner_norm_gt0 R (E n) _ (IP n) v).
pose u := inner_normalize (IP n) v.
have unit_u : N n u = 1 := inner_normalize_norm (IP n) nonzero_v.
have high_u : high u.
  change (is_true (c <= N l (q u))).
  have q_u : q u = (N n v)^-1 *: q v by rewrite /u /inner_normalize -!hom_as_linearE linearZ.
  have v0 : 0 < N n v := norm0.
  have inv0 : 0 <= (N n v)^-1 by rewrite invr_ge0 ltW.
  have norm_q_u : N l (q u) = N l (q v)/N n v.
    by rewrite q_u inner_normZ (ger0_norm inv0) mulrC.
  by rewrite norm_q_u ler_pdivlMr.
exists (N n v), u; split=> //; split; first by split.
by rewrite /u (inner_normalizeK (IP n) nonzero_v) /v addrC subrK.
Qed.

(** The passage from (11) to (12). A support point of large height
    yields a small ball entirely inside the cone. Its lower mass
    bound contradicts the small density at the vertex. *)
Theorem mk2_9_6_support_height_small (R0 theta : R) :
  is_measure mu -> 0 < R0 -> 0 < theta <= 1 ->
  (forall v, measure_approximate_tangent_cone hN mu k a v -> (set_val T : Hom (E n) (E n)) v = v) ->
  (forall z t, measure_support mu z -> 0 < t -> B z t `<=` B a R0 ->
    ((omega*t^+k)%:E <= mu (B z t))%E) ->
  exists d : R, 0 < d /\ forall s z, 0 < s <= d ->
    measure_support mu z -> B a s z -> N l (q (z-a)) < theta*s.
Proof.
move=> measure_mu R0_0 /andP[theta0 theta1] tangent lower_mass.
pose lambda := theta/2.
have lambda0 : 0 < lambda by rewrite /lambda divr_gt0 ?ltr0n.
have lambda1 : lambda <= 1 by rewrite /lambda ler_pdivrMr ?ltr0n // mul1r; exact: le_trans theta1 (ler1n R 2).
have double_lambda : lambda+lambda = theta by rewrite /lambda -splitr.
pose c := lambda/2.
have c0 : 0 < c by rewrite /c divr_gt0 ?ltr0n.
pose C := mk2_9_6_height_cone c.
pose restriction := measure_restrict mu C.
have zero := mk2_9_6_height_cone_density_zero measure_mu c0 tangent.
have measure_restriction := measure_restrict_is_measure measure_mu C.
pose eta := c^+k/2.
have eta0 : 0 < eta by rewrite /eta divr_gt0 ?exprn_gt0 ?ltr0n.
have [radius [radius0 small]] := (@metric_upper_density_zero_iff_small R (X n) k restriction a
  measure_restriction).1 zero.1 eta eta0.
pose d := Num.min R0 radius/4.
have d0 : 0 < d by rewrite /d divr_gt0 ?lt_min ?R0_0 ?radius0 ?ltr0n.
exists d; split=> // s z /andP[s0 sd] support_z za.
rewrite ltNge; apply/negP=> high_z.
have rs0 : 0 < 2*s by rewrite mulr_gt0 ?ltr0n.
have quarter0 : 0 <= (4:R)^-1 by rewrite invr_ge0 ler0n.
have rs_radius : 2*s < radius.
  have ds : d <= radius/4.
    by apply: (@ler_wpM2r R _ quarter0); rewrite ge_min lexx orbT.
  have step := @ler_wpM2l R 2 (ler0n R 2) _ _ (le_trans sd ds).
  have equal : 2*(radius/4) = radius/2 by field.
  rewrite equal in step.
  apply: le_lt_trans step _.
  by rewrite ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
have rs_R0 : 2*s <= R0.
  have ds : d <= R0/4.
    by apply: (@ler_wpM2r R _ quarter0); rewrite ge_min lexx.
  have step := @ler_wpM2l R 2 (ler0n R 2) _ _ (le_trans sd ds).
  have equal : 2*(R0/4) = R0/2 by field.
  rewrite equal in step; apply: le_trans step _.
  by rewrite ler_pdivrMr ?ltr0n // mulr_natr mulr2n lerDl ltW.
have ball_in_cone : B z (lambda*s) `<=` C `&` B a (2*s).
  move=> w zw.
  have aw : B a (2*s) w.
    apply: le_trans (metric_triangle a z w) _.
    have t_bound := @ler_wpM2r R s (ltW s0) _ _ lambda1.
    have sum := lerD za (le_trans zw (ltac:(by rewrite mul1r in t_bound; exact: t_bound))).
    have twice : s+s = 2*s by rewrite mulr_natl mulr2n.
    by rewrite twice in sum.
  have error : N l (q (z-w)) <= lambda*s.
    apply: le_trans (menne_projection_contract projections (z-w)).2 _.
    by move: zw; rewrite /metric_closed_ball /mkset inner_metric_distanceE.
  have sum : q (z-a) = q (z-w)+q (w-a).
    by rewrite -!hom_as_linearE -linearD addrA subrK.
  have height_z := le_trans high_z (ltac:(rewrite sum; exact: inner_norm_triangle (IP l) _ _)).
  have height_w : lambda*s <= N l (q (w-a)).
    have bound := le_trans height_z (lerD error (lexx _)).
    by move: bound; rewrite -double_lambda mulrDl lerD2l.
  have radial : N n (w-a) <= 2*s.
    by move: aw; rewrite /metric_closed_ball /mkset metric_sym inner_metric_distanceE.
  split; last exact: aw.
  split.
  - exact: lt_le_trans (mulr_gt0 lambda0 s0)
      (le_trans height_w (menne_projection_contract projections (w-a)).2).
  have step := @ler_wpM2l R c (ltW c0) _ _ radial.
  have equal : c*(2*s) = lambda*s by rewrite /c; field.
  by rewrite equal in step; exact: le_trans step height_w.
have ball_sub : B z (lambda*s) `<=` B a R0.
  by move=> w /ball_in_cone [_ at_w]; exact: le_trans at_w rs_R0.
have lower := lower_mass z (lambda*s) support_z (mulr_gt0 lambda0 s0) ball_sub.
have upper := metric_ball_density_value_bound rs0 (small _ (andb_true_intro (conj rs0 rs_radius))).
have bound := le_trans lower (le_trans (measure_mono measure_mu ball_in_cone) upper).
have positive : 0 < omega*(lambda*s)^+k :=
  mulr_gt0 (@euclidean_unit_ball_volumeE R k).2 (exprn_gt0 k (mulr_gt0 lambda0 s0)).
have scale : c*(2*s) = lambda*s by rewrite /c; field.
have half_mass : eta*(omega*(2*s)^+k) = (omega*(lambda*s)^+k)/2.
  have power_scale : (lambda*s)^+k = c^+k*(2*s)^+k by rewrite -scale exprMn.
  by rewrite /eta power_scale mulrACA [(2:R)^-1*(2*s)^+k]mulrC [c^+k*omega]mulrC !mulrA.
have impossible : omega*(lambda*s)^+k <= (omega*(lambda*s)^+k)/2.
  by move: bound; rewrite half_mass lee_fin.
lra.
Qed.

End DecayTangentConeHeight.

Section DecayStationarySupportHeight.
Variables (R : realType) (k l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation n := (k+l)%N.
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation B := (@metric_closed_ball R (X n)).
Variable U : set (X n).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (local_varifold_weight V).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).

Theorem mk2_9_6_stationary_support_height (a : X n) (R0 theta : R) :
  open U -> is_local_integral_varifold V ->
  @allard_local_total_first_variation R n k U V U = 0%E ->
  menne_3_14_projections T p q -> 0 < R0 -> B a R0 `<=` U -> 0 < theta <= 1 ->
  (forall v, measure_approximate_tangent_cone (inner_norm_real_norm (IP n)) mu k a v ->
    (set_val T : Hom (E n) (E n)) v = v) ->
  exists d : R, 0 < d /\ forall s z, 0 < s <= d ->
    measure_support mu z -> B a s z -> N l (q (z-a)) < theta*s.
Proof.
move=> open_U integral_V stationary projections R0_0 admissible theta_range tangent.
have measure_mu := local_varifold_weight_is_measure integral_V.1.
apply: (@mk2_9_6_support_height_small R k l mu a T p q projections R0 theta
  measure_mu R0_0 theta_range tangent)=> z t support_z t0 sub.
exact: (@mk2_9_6_support_ball_lower R n k U V z t
  open_U integral_V stationary support_z t0 (subset_trans sub admissible)).
Qed.

End DecayStationarySupportHeight.
