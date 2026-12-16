(** Kolasiński, Lemma 9.10, the centred first tilt bound of 8.2.
    Restrict over the compact ball to apply Hölder's inequality,
    then compare the mass of the ball with its stationary lower bound. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions
  reals ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricClosedBalls EuclideanClosedBallCompact EuclideanBallVolume
  MeasureUP MeasureBasic MeasurePushforward MeasureDensity ContinuousRadonDensity SummableRealFunctionUP
  RadonMeasureUP RadonBorelRegularity MetricDensities PartialFunctionUP ExtendedPositivePower ExtendedPositivePowerOrder.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardCompactnessStatement AllardLocalIntegralDensity AllardMonotonicityDensity.
From Menne2010 Require Import MultilayerStatements.
From MK2 Require Import HeightCylinderGeometry Section8LemmaSetting Section8TiltMeasures Section8TiltBallBound
  DecayStationaryMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayCentredTilt.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable U : set X.
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Variable T : projection_grassmann R n k.
Local Notation mu := (local_varifold_weight V).
Local Notation variation := (@allard_local_total_first_variation R n k U V).
Local Notation first_tilt := (menne_local_tilt T V).
Local Notation second_tilt := (mk2_squared_tilt T (allard_local_to_ambient V)).
Local Notation B a rho := (@metric_closed_ball R X a rho).
Local Notation omega := (@euclidean_unit_ball_volume R k).

Lemma mk2_9_10_local_tilt_holder (C : set X) :
  allard_local_varifold V -> compact C -> C `<=` U ->
  [ /\ mu C \is a fin_num, first_tilt C \is a fin_num,
    second_tilt C \is a fin_num, 0 <= fine (first_tilt C) &
    fine (first_tilt C)^+2 <= 2*k%:R*fine (mu C)*fine (second_tilt C) ].
Proof.
move=> is_V compact_C C_U.
pose W := @allard_local_base_cut R n k U V C.
have is_W : is_varifold W := allard_local_base_cut_varifold is_V compact_C C_U.
have [measure_W radon_W] := is_W.
have [measure_weight radon_weight] := allard_3_1 is_W.
have [[measure_first radon_first] [measure_second radon_second]] := mk2_section8_tilt_radon T is_W.
have inside : (pi @^-1` C) `<=` (pi @^-1` C) by [].
have weight_E : varifold_weight W C = mu C.
  exact: (@allard_local_base_cut_agreement R n k U V C _ inside).
have first_E : mk2_hilbert_tilt T W C = first_tilt C.
  exact: (@allard_local_base_cut_density_agreement R n k U V C _
    (real_total_integrand (mk2_hilbert_tilt_weight T)) is_V compact_C C_U inside).
have second_E : mk2_squared_tilt T W C = second_tilt C.
  exact: (@allard_local_base_cut_density_agreement R n k U V C _
    (real_total_integrand (mk2_squared_tilt_weight T)) is_V compact_C C_U inside).
rewrite -weight_E -first_E -second_E.
split.
- rewrite (ge0_fin_numE (measure_nonnegative measure_weight C)).
  exact: (radon_compact_finite radon_weight compact_C).
- rewrite (ge0_fin_numE (measure_nonnegative measure_first C)).
  exact: (radon_compact_finite radon_first compact_C).
- rewrite (ge0_fin_numE (measure_nonnegative measure_second C)).
  exact: (radon_compact_finite radon_second compact_C).
- exact: fine_ge0 (measure_nonnegative measure_first C).
exact: (mk2_section8_squared_tilt_bound T is_W compact_C).
Qed.

Theorem mk2_9_10_centred_first_tilt (Q : nat) (rho c : R) :
  (0 < k)%N -> (0 < Q)%N -> 0 < rho -> 0 < c ->
  open U -> B (0:X) rho `<=` U -> allard_local_varifold V -> variation U = 0%E ->
  partial_function_graph (metric_density k mu) (0:X) (Q%:R)%:E ->
  (second_tilt (B (0%R:X) rho) < ((c^+2/(2*k%:R))*(omega*rho^+k))%:E)%E ->
  (first_tilt (B (0%R:X) rho) < c%:E * mu (B (0%R:X) rho))%E.
Proof.
move=> k0 Q0 rho0 c0 open_U ball_U is_V stationary density second_bound.
have compact_B := @euclidean_closed_metric_ball_compact R n 0 rho.
have [finite_mass finite_first finite_second first0 holder] :=
  mk2_9_10_local_tilt_holder is_V compact_B ball_U.
have [d [density_d lower]] := @mk2_9_6_stationary_mass_lower R n k U V 0 rho
  open_U is_V stationary rho0 ball_U.
have d_Q := EFin_inj (partial_function_single_valued density_d density).
pose mass := fine (mu (B 0 rho)).
pose lower_mass := omega*rho^+k.
have lower0 : 0 < lower_mass := mulr_gt0 (euclidean_unit_ball_volumeE R k).2 (exprn_gt0 k rho0).
rewrite d_Q -(fineK finite_mass) lee_fin in lower.
have lower_mass_bound : lower_mass <= mass.
  have Q1 : (1:R) <= Q%:R by rewrite ler1n.
  have compare := @ler_wpM2r R lower_mass (ltW lower0) 1 Q%:R Q1.
  rewrite /lower_mass mul1r mulrA in compare.
  exact: le_trans compare lower.
have mass0 := lt_le_trans lower0 lower_mass_bound.
have k_pos : (0:R) < k%:R by rewrite ltr0n.
have factor0 : 0 < 2*k%:R*mass by rewrite !mulr_gt0 ?ltr0n.
rewrite -(fineK finite_second) lte_fin in second_bound.
have weighted : 2*k%:R*mass*fine (second_tilt (B 0 rho)) < 2*k%:R*mass*(c^+2/(2*k%:R)*lower_mass).
  by rewrite ltr_pM2l.
have cancel : 2*k%:R*mass*(c^+2/(2*k%:R)*lower_mass) = c^+2*(mass*lower_mass).
  field; exact: lt0r_neq0 k_pos.
rewrite cancel in weighted.
have square_bound : fine (first_tilt (B 0 rho))^+2 < (c*mass)^+2.
  apply: (le_lt_trans holder); apply: (lt_le_trans weighted).
  rewrite exprMn [mass^+2]expr2.
  exact: (@ler_wpM2l R _ (sqr_ge0 c) _ _ (@ler_wpM2l R mass (ltW mass0) _ _ lower_mass_bound)).
rewrite -(fineK finite_mass) -(fineK finite_first) -EFinM lte_fin.
have rhs0 : 0 <= c*mass := mulr_ge0 (ltW c0) (ltW mass0).
by move: square_bound; rewrite (ltr_sqr first0 rhs0).
Qed.

Theorem mk2_9_10_centred_conditions (Q : nat) (r gamma : R) :
  (2 <= k)%N -> (0 < Q)%N -> 0 < gamma ->
  open U -> allard_local_varifold V -> variation U = 0%E ->
  partial_function_graph (metric_density k mu) (0:X) (Q%:R)%:E ->
  (forall rho, 0 < rho < 4*r -> B (0:X) rho `<=` U) ->
  (forall rho, 0 < rho < 4*r ->
    (mu (B (0%R:X) rho) <= ((Q%:R+1/2)*omega*rho^+k)%:E)%E) ->
  let c := ((4:R)^+k.+1)^-1*gamma in
  (forall rho, 0 < rho < 4*r ->
    (second_tilt (B (0%R:X) rho) < ((c^+2/(2*k%:R))*(omega*rho^+k))%:E)%E) ->
  mk2_8_2_centred gamma r T V.
Proof.
move=> dim Q0 gamma0 open_U is_V stationary density included upper c small_tilt.
have measure_mu := local_varifold_weight_is_measure is_V.
have k0 : (0 < k)%N := leq_trans (ltn0Sn 1) dim.
have Qpos : (0:R) < Q%:R by rewrite ltr0n.
have Q1 : (1:R) <= Q%:R by rewrite ler1n.
have c0 : 0 < c by rewrite /c mulr_gt0 ?invr_gt0 ?exprn_gt0 ?ltr0n.
have exponent0 : (0:R) < 1-k%:R^-1.
  rewrite subr_gt0 invf_lt1 ?ltr0n //; by rewrite ltr1n.
have weight_lower rho : 0 < rho < 4*r -> ((Q%:R*omega*rho^+k)%:E <= mu (B (0%R:X) rho))%E.
  move=> /[dup] range /andP[rho0 _].
  have [d [density_d lower]] := @mk2_9_6_stationary_mass_lower R n k U V 0 rho
    open_U is_V stationary rho0 (included rho range).
  by rewrite (EFin_inj (partial_function_single_valued density_d density)) in lower.
split.
- move=> rho /[dup] range /andP[rho0 _].
  rewrite (allard_stationary_local_zero is_V stationary (included rho range)).
  have mass0 : (0 < mu (B (0%R:X) rho))%E.
    apply: lt_le_trans _ (weight_lower rho range); rewrite lte_fin !mulr_gt0 ?exprn_gt0 //.
    exact: (euclidean_unit_ball_volumeE R k).2.
  have power0 : (0 < extended_positive_power (mu (B (0%R:X) rho)) (1-k%:R^-1))%E.
    have order := @extended_positive_power_strict_order R 0 (mu (B (0%R:X) rho)) (1-k%:R^-1)
      (lexx _) (ltW mass0) exponent0.
    by rewrite -(extended_positive_power_zero exponent0) order.
  have cE : (0 < c%:E)%E by rewrite lte_fin.
  exact: mule_gt0 cE power0.
- move=> rho /[dup] range /andP[rho0 _].
  exact: (mk2_9_10_centred_first_tilt k0 Q0 rho0 c0 open_U (included rho range) is_V stationary
    density (small_tilt rho range)).
exists (Q%:R:R); split=> // rho /[dup] range /andP[rho0 _].
have factor0 : 0 <= omega*rho^+k := mulr_ge0 (ltW (euclidean_unit_ball_volumeE R k).2) (exprn_ge0 _ (ltW rho0)).
have factor a : a*(omega*rho^+k*Q%:R) = (a*Q%:R)*(omega*rho^+k) by ring.
split.
- apply: le_trans _ (weight_lower rho range); rewrite lee_fin factor -[in leRHS]mulrA.
  apply: (@ler_wpM2r R _ factor0).
  have half : (1-1/2:R) <= 1 by lra.
  rewrite -[leRHS]mul1r; exact: (@ler_wpM2r R _ (ltW Qpos) _ _ half).
apply: le_trans (upper rho range) _; rewrite lee_fin factor -[in leLHS]mulrA.
apply: (@ler_wpM2r R _ factor0).
lra.
Qed.

(** In 9.10 and 9.12 the first variation term of Xi vanishes.
    The remaining squared tilt increases with the cylinder. *)
Theorem mk2_9_10_stationary_Xi_le_cylinder_tilt (s t : R) :
  (2 <= k)%N -> allard_local_varifold V -> variation U = 0%E -> 3*s <= t ->
  let C r := @mk2_closed_cylinder R n k T (0:X) r r in
  C (3*s) `<=` U -> (mk2_8_2_Xi T V s <= second_tilt (U `&` C t))%E.
Proof.
move=> dim is_V stationary larger C included.
have zero := allard_stationary_local_zero is_V stationary included.
have dim1 : (1:R) < k%:R by rewrite ltr1n.
have dim0 : (0:R) < k%:R := lt_trans ltr01 dim1.
have exponent0 : (0:R) < (1-k%:R^-1)^-1.
  by rewrite invr_gt0 subr_gt0 invf_lt1.
have measure_V := measure_pushforward_is_measure set_val is_V.1.
have measure_tilt : is_measure second_tilt.
  apply: (@measure_pushforward_is_measure R GB X pi).
  exact: (@measure_with_density_is_measure R GB _ measure_V _
    (@continuous_radon_density_nonnegative R GB _ measure_V (mk2_squared_tilt_weight T) (fun z => sqr_ge0 _))).
have sub : C (3*s) `<=` U `&` C t.
  move=> z inside; split; first exact: included z inside.
  have [along across] := inside.
  exact: (conj (le_trans along larger) (le_trans across larger)).
rewrite /mk2_8_2_Xi -/C zero (extended_positive_power_zero exponent0) add0e.
exact: (@measure_mono R X second_tilt measure_tilt _ _ sub).
Qed.

End DecayCentredTilt.
