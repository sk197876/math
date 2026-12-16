(** Kolasiński, Lemma 9.10, the mass and domain hypotheses of 8.2.
    Apply stationary monotonicity on the concentric balls and use
    the cylinder geometry and annulus estimate of 9.7. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom InnerMetric InnerNorm
  MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MeasureUP MeasureBasic MeasureSupport
  EuclideanBallVolume MetricDensities PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardLocalIntegralDensity AllardCompactnessStatement AllardMonotonicityDensity AllardBesicovitchMeasures.
From Federer Require Import MeasureSplit.
From Menne2010 Require Import MultilayerStatements ApproximationStatement.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting DecayCylinderBounds DecayStationaryMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayApproximationSetting.
Variables (R : realType) (k l Q : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation n := (k+l)%N.
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation Loc W := (@metric_subset R GB (pi @^-1` W)).
Local Notation B t := (@metric_closed_ball R (X n) 0 t).
Local Notation O t := (@metric_open_ball R (X n) 0 t).
Local Notation omega := (euclidean_unit_ball_volume R k).
Variables (r delta : R) (T : projection_grassmann R n k).
Variables (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Variable U : set (X n).
Variable V : set (Loc U) -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation variation := (@allard_local_total_first_variation R n k U V).
Local Notation C t h := (menne_cylinder T 0 t h%:E).

Theorem mk2_9_10_data_from_stationary :
  (2 <= k)%N -> (0 < l)%N -> (0 < Q)%N -> 0 < r -> 0 < delta < 1/2 ->
  mk2_8_2_projections T p q -> open U -> O (4*r) `<=` U ->
  is_local_integral_varifold V -> variation U = 0%E ->
  partial_function_graph (metric_density k mu) (0:X n) (Q%:R)%:E ->
  (mu (B (4*r)) <= ((Q%:R+1/2)*omega*(4*r)^+k)%:E)%E ->
  (mu (C r r) <= ((Q%:R+1-delta)*omega*r^+k)%:E)%E ->
  (forall z, measure_support mu z -> N n z <= 2*r -> N l (q z) <= ((1-2*delta)/4)*N n z) ->
  mk2_8_2_data Q (2*Q%:R*(4:R)^+k) delta r r%:E T p q V.
Proof.
move=> dim codim Q0 r0 /[dup] delta_range /andP[d0 d_half] frame open_U open_four integral_V stationary
  density upper_ball upper_cylinder height.
have projections := mk2_8_2_projections_menne frame.
have is_V := integral_V.1.
have measure_mu := local_varifold_weight_is_measure is_V.
have U0_inside : mk2_8_2_U0 T r r%:E `<=` O (4*r) :=
  @mk2_9_7_cylinder_neighbourhood R k l T p q projections r r0.
have small_ball : B r `<=` U.
  move=> z near; apply: open_four; apply: le_lt_trans near _.
  by rewrite -[ltLHS]mul1r ltr_pM2r // ltr1n.
have [d [value lower]] := @mk2_9_6_stationary_mass_lower R n k U V 0 r open_U is_V stationary r0 small_ball.
rewrite -(EFin_inj (partial_function_single_valued density value)) in lower.
have lower_cylinder := @mk2_9_7_cylinder_mass_lower R k l T p q projections mu Q r measure_mu lower.
have alpha0 := ltW (@euclidean_unit_ball_volumeE R k).2.
have rpow0 : 0 <= r^+k := exprn_ge0 _ (ltW r0).
have d1 : delta <= 1.
  apply: le_trans (ltW d_half) _.
  by rewrite ler_pdivrMr ?ltr0n // mul1r ler1n.
split.
- split=> //.
  have margin : 2*delta < 1.
    by rewrite mulrC -ltr_pdivlMr ?ltr0n.
  by rewrite lte_fin -[ltRHS]mul1r ltr_pM2r.
- exact: frame.
- split=> //; first exact: subset_trans U0_inside open_four.
  move=> K _ K_U; by rewrite (allard_stationary_local_zero is_V stationary K_U) ltey.
- split=> //.
  + apply: le_trans _ lower_cylinder; rewrite lee_fin.
    apply: (@ler_wpM2r R _ rpow0); apply: (@ler_wpM2r R _ alpha0).
    by rewrite -addrA -[leRHS]addr0 lerD2l addrC subr_le0.
  have zero := @mk2_9_7_cylinder_annulus_null R k l T p q projections mu r delta measure_mu r0 delta_range height.
  have upper_height : r%:E + (delta*r)%:E = ((1+delta)*r)%:E.
    by rewrite -EFinD mulrDl mul1r.
  have lower_height : (r%:E - (2*delta*r)%:E = ((1-2*delta)*r)%:E)%E.
    by rewrite -EFinB mulrBl mul1r.
  by rewrite upper_height lower_height zero lee_fin !mulr_ge0 ?subr_ge0.
have U0_closed : mk2_8_2_U0 T r r%:E `<=` B (4*r).
  by move=> z near; exact: ltW (U0_inside z near).
have upper_mass := measure_mono measure_mu U0_closed.
apply: le_trans (le_trans upper_mass upper_ball) _; rewrite lee_fin.
have Q1 : (1:R) <= Q%:R by rewrite ler1n.
have half : (1/2:R) <= Q%:R.
  apply: le_trans _ Q1; by rewrite ler_pdivrMr ?ltr0n // mul1r ler1n.
have ball_power0 : 0 <= (4*r)^+k by rewrite exprn_ge0 ?mulr_ge0 ?ler0n ?ltW.
have cmp : (Q%:R+1/2)*omega*(4*r)^+k <= (2*Q%:R)*omega*(4*r)^+k.
  apply: (@ler_wpM2r R _ ball_power0); apply: (@ler_wpM2r R _ alpha0).
  by rewrite mulr_natl mulr2n lerD2l.
have scale : (2*Q%:R)*omega*(4*r)^+k = (2*Q%:R*4^+k)*omega*r^+k.
  by rewrite exprMn; ring.
by rewrite scale in cmp.
Qed.

(** In 9.10 the weight of the thin cylinder is at least the mass
    of the concentric ball. The support height bound puts every
    supporting point of the ball inside the cylinder. *)
Theorem mk2_9_10_thin_cylinder_mass (s : R) :
  0 < s -> 0 <= delta -> open U -> B s `<=` U ->
  mk2_8_2_projections T p q -> allard_local_varifold V -> variation U = 0%E ->
  partial_function_graph (metric_density k mu) (0:X n) (Q%:R)%:E ->
  (forall z, B s z -> measure_support mu z -> N l (q z) <= delta*N n z) ->
  ((Q%:R*omega*s^+k)%:E <= mu (C s (delta*s)))%E.
Proof.
move=> s0 delta0 open_U ball_U frame is_V stationary density height.
have projections := mk2_8_2_projections_menne frame.
have measure_mu := local_varifold_weight_is_measure is_V.
have [d [density_d lower]] := @mk2_9_6_stationary_mass_lower R n k U V 0 s
  open_U is_V stationary s0 ball_U.
rewrite (EFin_inj (partial_function_single_valued density_d density)) in lower.
have cover : B s `<=` (~` measure_support mu) `|` C s (delta*s).
  move=> z Bz; case: (pselect (measure_support mu z))=> [support_z | absent]; last by left.
  right.
  have size : N n z <= s.
    by move: Bz; rewrite /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN.
  have [along across squares] := menne_projection_norms projections z.
  rewrite /menne_cylinder /mkset subr0 along across lee_fin.
  split; last exact: le_trans (height z Bz support_z) (ler_wpM2l delta0 size).
  apply: le_trans _ size.
  have bound : (N k (p z))^+2 <= (N n z)^+2.
    by rewrite squares lerDl sqr_ge0.
  by move: bound; rewrite ler_pXn2r ?nnegrE ?inner_norm_nonnegative.
have compare := @measure_binary_cover R (X n) mu measure_mu (B s) (~` measure_support mu) (C s (delta*s)) cover.
rewrite (@allard_support_complement_null R n mu measure_mu) add0e in compare.
exact: le_trans lower compare.
Qed.

End DecayApproximationSetting.
