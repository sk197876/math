(** Kolasiński, Lemma 9.7(f). Apply the integral tilt comparison
    to the open ball used for the uniform first tilt. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  MetricSubsetBackground MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact
  MeasureUP MeasureBasic MeasureSupport MeasurePushforward MeasureDensity MeasureDensityNullSets MeasureAlmostUP FatouNullRestriction
  RadonMeasureUP EuclideanBallVolume ContinuousRadonDensity SummableRealFunctionUP RealDilationSlack.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardLocalVarifoldOpenRestriction AllardLocalFiniteAmbient AllardCompactnessStatement AllardLocalIntegralDensity.
From Menne2010 Require Import MultilayerStatements.
From MK2 Require Import Section8TiltMeasures Section8TiltBallBound DecayStationaryMass DecayCylinderTilt.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayOpenBallTilt.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variables (U : set X) (V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R).
Variable T : projection_grassmann R n m.
Local Notation mu := (local_varifold_weight V).
Local Notation tilt1 := (menne_local_tilt T V).
Local Notation tilt2 := (mk2_squared_tilt T (allard_local_to_ambient V)).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Variables (z : X) (t : R).
Local Notation B := (@metric_closed_ball R X z t).
Local Notation O := (@metric_open_ball R X z t).
Local Notation W := (@allard_local_open_restrict R n m U O V).
Local Notation Wa := (allard_local_to_ambient W).

Theorem mk2_9_7_open_ball_tilt_holder :
  allard_local_varifold V -> B `<=` U ->
  [ /\ mu O \is a fin_num, tilt1 O \is a fin_num, tilt2 O \is a fin_num,
    0 <= fine (tilt1 O) & fine (tilt1 O)^+2 <= 2 * m%:R*fine (mu O)*fine (tilt2 O) ].
Proof.
move=> is_V B_U.
have open_O := @metric_open_ball_open R X z t.
have O_B : O `<=` B by move=> y near; exact: ltW near.
have O_U := subset_trans O_B B_U.
have compact_B := @euclidean_closed_metric_ball_compact R n z t.
have is_W := @allard_local_open_restrict_varifold R n m U O O_U open_O V is_V.
pose Vb := @allard_local_base_cut R n m U V B.
have is_Vb := @allard_local_base_cut_varifold R n m U V B is_V compact_B B_U.
have cap : (mu B < +oo)%E.
  have [_ radon_base] := allard_3_1 is_Vb.
  have weight_b : varifold_weight Vb B = mu B :=
    @allard_local_base_cut_agreement R n m U V B _ (@subset_refl GB (pi @^-1` B)).
  rewrite -weight_b.
  exact (@radon_compact_finite R X (varifold_weight Vb) radon_base B compact_B).
have finite_W : (W setT < +oo)%E.
  have whole : W setT = local_varifold_weight W O.
    rewrite /local_varifold_weight /varifold_weight /allard_local_to_ambient /measure_pushforward.
    by congr W; apply/seteqP; split=> y // _; exact: set_valP y.
  rewrite whole allard_local_open_restrict_weight_agree //.
  exact: le_lt_trans (measure_mono (local_varifold_weight_is_measure is_V) O_B) cap.
have is_Wa := @allard_finite_local_to_ambient_varifold R n m O W open_O is_W finite_W.
have Wa_measure := varifold_measure is_Wa.
have [[measure_1 radon_1] [measure_2 radon_2]] := mk2_section8_tilt_radon T is_Wa.
have [measure_mass radon_mass] := allard_3_1 is_Wa.
have null_outside : measure_almost_everywhere Wa (pi @^-1` O).
  rewrite /measure_almost_everywhere allard_local_open_restrict_ambient setIC setICr.
  exact: measure_empty (measure_pushforward_is_measure set_val is_V.1).
have actual_mass : varifold_weight Wa B = mu O.
  change (local_varifold_weight W B = mu O).
  by rewrite allard_local_open_restrict_weight (setIidr O_B).
have moment (f : GB -> R^o) (nonneg : forall y, 0 <= f y) :
    measure_with_density Wa (real_total_integrand f) (pi @^-1` B) =
    measure_with_density (allard_local_to_ambient V) (real_total_integrand f) (pi @^-1` O).
  pose A := pi @^-1` O.
  pose nu := measure_with_density Wa (real_total_integrand f).
  have law := measure_with_density_laws Wa (real_total_integrand f).
  have norm_nu := @continuous_radon_density_nonnegative R GB Wa Wa_measure f nonneg.
  have meas_nu := measure_with_density_is_measure Wa_measure norm_nu.
  have full_nu := @measure_density_almost_everywhere R GB Wa nu Wa_measure _ A law null_outside.
  have a_sub : A `<=` pi @^-1` B by move=> y hy; exact: O_B _ hy.
  have preserved := @measure_conull_intersection_value R GB nu meas_nu A (pi @^-1` B) full_nu.
  rewrite (setIidr a_sub) in preserved.
  change (nu (pi @^-1` B) = measure_with_density (allard_local_to_ambient V) (real_total_integrand f) A).
  apply: trans_eq (esym preserved) _.
  exact: (@allard_local_open_restrict_with_density R n m U O open_O V _ A is_V (@subset_refl _ A)).
have actual_1 : mk2_hilbert_tilt T Wa B = tilt1 O.
  apply: moment=> y; exact: inner_norm_nonnegative _ _.
have actual_2 : mk2_squared_tilt T Wa B = tilt2 O.
  apply: moment=> y; exact: sqr_ge0 _.
rewrite -actual_mass -actual_1 -actual_2.
split.
- rewrite (ge0_fin_numE (measure_nonnegative measure_mass B)).
  exact (@radon_compact_finite R X (varifold_weight Wa) radon_mass B compact_B).
- rewrite (ge0_fin_numE (measure_nonnegative measure_1 B)).
  exact (@radon_compact_finite R X (mk2_hilbert_tilt T Wa) radon_1 B compact_B).
- rewrite (ge0_fin_numE (measure_nonnegative measure_2 B)).
  exact (@radon_compact_finite R X (mk2_squared_tilt T Wa) radon_2 B compact_B).
- exact: fine_ge0 (measure_nonnegative measure_1 _).
exact: (@mk2_section8_squared_tilt_bound R n m Wa T is_Wa B compact_B).
Qed.

Theorem mk2_9_7_uniform_open_ball_tilt (epsilon : R) :
  (0 < m)%N -> 0 < t -> 0 < epsilon -> open U -> is_local_integral_varifold V ->
  @allard_local_total_first_variation R n m U V U = 0%E -> B `<=` U -> measure_support mu z ->
  (tilt2 O <= ((epsilon^+2/(8 * m%:R))*omega*t^+m)%:E)%E ->
  (tilt1 O <= epsilon%:E*mu O)%E.
Proof.
move=> m0 t0 eps0 open_U integral_V stationary B_U supported upper.
have [mass_fin first_fin second_fin first0 holder] := @mk2_9_7_open_ball_tilt_holder integral_V.1 B_U.
have mass : ((omega*t^+m)%:E <= mu O)%E.
  rewrite leNgt; apply/negP=> smaller.
  rewrite -(fineK mass_fin) lte_fin in smaller.
  have [d [d1 scaled]] := real_positive_dilation_cost_slack m smaller.
  have d0 := lt_trans ltr01 d1.
  pose u := t/d.
  have u0 : 0 < u := divr_gt0 t0 d0.
  have ut : u < t by rewrite /u ltr_pdivrMr // -[ltLHS]mulr1 ltr_pM2l.
  have sub : metric_closed_ball z u `<=` O by move=> y near; exact: le_lt_trans near ut.
  have sub_U := subset_trans sub (fun y near => B_U y (ltW near)).
  have lower := @mk2_9_6_support_ball_lower R n m U V z u open_U integral_V stationary supported u0 sub_U.
  have bound := le_trans lower (measure_mono (local_varifold_weight_is_measure integral_V.1) sub).
  rewrite -(fineK mass_fin) lee_fin in bound.
  have rescaled := @ler_wpM2r R _ (exprn_ge0 m (ltW d0)) _ _ bound.
  rewrite -[in leLHS]mulrA -exprMn /u divfK ?gt_eqF // in rescaled.
  by move: (lt_le_trans scaled rescaled); rewrite ltxx.
rewrite -(fineK mass_fin) lee_fin in mass.
rewrite -(fineK second_fin) lee_fin in upper.
have lower0 : 0 < omega*t^+m := mulr_gt0 (@euclidean_unit_ball_volumeE R m).2 (exprn_gt0 m t0).
have cap := @mk2_9_7_relative_first_tilt R m epsilon (omega*t^+m) (fine (mu O))
  (fine (tilt1 O)) (fine (tilt2 O)) m0 eps0 lower0 mass first0 holder (ltac:(by rewrite -mulrA in upper)).
by rewrite -(fineK first_fin) -(fineK mass_fin) -EFinM lee_fin; exact: ltW cap.
Qed.

End DecayOpenBallTilt.
