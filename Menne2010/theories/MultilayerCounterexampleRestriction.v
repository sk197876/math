(** Menne (2010), proof of Lemma 3.6, pp. 381–382. Restrict a
    counterexample to its open union of finite mass and regard the
    restriction as a finite ambient varifold. The density, the tilt
    and the first variation used on smaller balls agree locally. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricDensities MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact
  MeasureUP MeasureBasic MeasureSupport
  MeasurePushforward PositiveRadiusEventualCongruence.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction
  AllardLocalFiniteAmbientIntegral AllardFirstVariationLocality AllardFirstVariationFunctional
  AllardLocalFirstVariation.
From Menne2010 Require Import MultilayerStatements ApproximationPreliminaries.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerCounterexampleRestriction.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation L W := (@metric_subset R GB (pi @^-1` W)).
Variables (U W : set X) (V : set (L W) -> \bar R).
Hypotheses (U_W : U `<=` W) (open_U : open U) (integral_V : is_local_integral_varifold V).
Local Notation mu := (@local_varifold_weight R n k W V).
Local Notation restrict := (@allard_local_open_restrict R n k W U V).
Local Notation ambient := (@allard_local_to_ambient R n k U restrict).
Local Notation nu := (varifold_weight ambient).

Lemma menne_3_6_restricted_counterexample_weight (A : set X) :
  nu A = mu (A `&` U).
Proof. exact: allard_local_open_restrict_weight. Qed.

Lemma menne_3_6_restricted_counterexample_total : ambient setT = mu U.
Proof.
have total : ambient setT = nu U.
  rewrite /local_varifold_weight /varifold_weight /allard_local_to_ambient /measure_pushforward preimage_setT.
  congr restrict; apply/seteqP; split=> z _ //.
  exact: set_valP z.
by rewrite total menne_3_6_restricted_counterexample_weight setIid.
Qed.

Hypothesis finite : (mu U < +oo)%E.

Lemma menne_3_6_restricted_counterexample_integral : is_integral_varifold ambient.
Proof.
apply: (@allard_finite_local_to_ambient_integral R n k U restrict open_U
  (allard_local_open_restrict_integral U_W open_U integral_V)).
have mass : restrict setT = ambient setT.
  by rewrite /allard_local_to_ambient /measure_pushforward preimage_setT.
by rewrite mass menne_3_6_restricted_counterexample_total.
Qed.

Lemma menne_3_6_restricted_counterexample_support (x : X) :
  U x -> (measure_support nu x <-> measure_support mu x).
Proof. by move=> Ux; exact: (menne_open_restrict_support open_U integral_V.1 Ux). Qed.

Lemma menne_3_6_restricted_counterexample_lower_density (x : X) :
  U x -> lower_metric_density k nu x = lower_metric_density k mu x.
Proof.
move=> Ux.
have [e e0 local] := (metricType_numDomainType.nbhs_mdistP x U).1
  (open_nbhs_nbhs (conj open_U Ux)).
have same p : 0 < p < e -> metric_ball_density k nu x p = metric_ball_density k mu x p.
  move=> /andP[_ pe]; rewrite /metric_ball_density menne_3_6_restricted_counterexample_weight setIidl //.
  by move=> y close; exact: local y (le_lt_trans close pe).
exact: (@positive_radius_limits_eventual_congr R (metric_ball_density k nu x) (metric_ball_density k mu x) e e0 same).2.
Qed.

Lemma menne_3_6_restricted_counterexample_tilt (T : projection_grassmann R n k) (A : set X) :
  A `<=` U -> menne_tilt_measure T ambient A = menne_local_tilt T V A.
Proof. by move=> A_U; exact: (menne_open_restrict_tilt open_U T integral_V.1 A_U). Qed.

Lemma menne_3_6_restricted_counterexample_variation (C A : set X) :
  compact C -> C `<=` U -> A `<=` interior C ->
  total_first_variation ambient A = @allard_local_total_first_variation R n k W V A.
Proof.
move=> compact_C C_U A_inside.
have is_restrict := allard_local_open_restrict_varifold U_W open_U integral_V.1.
have A_U : A `<=` U := subset_trans A_inside (subset_trans (@interior_subset X C) C_U).
rewrite -(allard_local_open_restrict_variation U_W open_U integral_V.1 A_U).
rewrite (@allard_local_total_first_variationE R n k U restrict is_restrict C A compact_C C_U A_inside).
pose cut := allard_local_base_cut restrict C.
have is_cut := allard_local_base_cut_varifold is_restrict compact_C C_U.
have agreement B : B `<=` pi @^-1` interior C -> cut B = ambient B.
  move=> B_inside.
  exact: (@allard_local_base_cut_agreement R n k U restrict C B
    (fun z Bz => @interior_subset X C (pi z) (B_inside z Bz))).
symmetry; exact: (@allard_first_variation_locality R n k cut ambient (interior C) is_cut
  menne_3_6_restricted_counterexample_integral.1 (@open_interior X C) agreement A A_inside).
Qed.

Lemma menne_3_6_restricted_counterexample_good_ball
    (T : projection_grassmann R n k) (a : X) (p t epsilon : R) :
  0 < p < t -> @metric_open_ball R X a t `<=` U ->
  @menne_good_ball R k l mu (@allard_local_total_first_variation R n k W V)
    (menne_local_tilt T V) epsilon a p ->
  @menne_good_ball R k l nu (total_first_variation ambient) (menne_tilt_measure T ambient) epsilon a p.
Proof.
move=> /andP[p0 pt] ball_inside small.
pose b := (p+t)/2.
have pb : p < b by rewrite /b ltr_pdivlMr ?ltr0n // mulr_natr mulr2n ltrD2l.
have bt : b < t by rewrite /b ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrD2r.
pose C := @metric_closed_ball R X a b.
pose A := @metric_closed_ball R X a p.
have compact_C : compact C := @euclidean_closed_metric_ball_compact R n a b.
have C_U : C `<=` U by move=> y near; exact: ball_inside y (le_lt_trans near bt).
have A_B : A `<=` @metric_open_ball R X a b by move=> y near; exact: le_lt_trans near pb.
have B_C : @metric_open_ball R X a b `<=` C by move=> y near; exact: ltW near.
have A_inside : A `<=` interior C.
  apply: subset_trans A_B _.
  by rewrite -(@open_subsetE X (@metric_open_ball R X a b) C (@metric_open_ball_open R X a b)).
have A_U := subset_trans A_inside (subset_trans (@interior_subset X C) C_U).
by rewrite /menne_good_ball -/A (menne_3_6_restricted_counterexample_variation compact_C C_U A_inside)
  (menne_3_6_restricted_counterexample_tilt T A_U) menne_3_6_restricted_counterexample_weight (setIidl A_U).
Qed.

End MultilayerCounterexampleRestriction.
