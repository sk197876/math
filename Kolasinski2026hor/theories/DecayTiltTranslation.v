(** Kolasiński, Lemma 9.6. Under the similarity of factor one the
    Grassmann coordinate is fixed, so the quadratic tilt integrals
    on corresponding closed balls are equal. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  HilbertFormCompactness NormMetric MetricSubsetBackground MetricClosedBalls EuclideanClosedBallCompact
  MeasureUP MeasureBasic MeasurePushforward MeasureScaleIntegral MeasureAlmostUP MeasureAlmostBasic MeasureDensity
  MeasureSubsetIntegral PushforwardMeasurableSets PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  PartialExtendedOrderLoci RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP TopologicalBorel BorelFunctionUP
  ContinuousRadonDensity ContinuousBorelPreimages PushforwardMeasurabilityTransfer PushforwardMeasurableFunctions MeasurableFunctionUP
  SummableRealFunctionUP NuDeformationWeightTransport
  MeasureBoundGraphEquivalence.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalVarifoldSimilarity.
From MK2 Require Import Section8TiltMeasures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayTiltTranslation.
Variables (R : realType) (n m : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation XN := (real_norm_metric_space (inner_norm_real_norm IP)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation Loc U := (@metric_subset R GB (pi @^-1` U)).
Variables (a : X) (U : set X) (V : set (Loc U) -> \bar R) (T : projection_grassmann R n m).
Local Notation f := ((@allard_similarity R n 1 a) : X -> X).
Local Notation g := ((@allard_similarity_inverse R n 1 a) : X -> X).
Local Notation fs := (@allard_bundle_similarity R n m 1 a).
Local Notation U0 := (g @^-1` U).
Variable admissible : forall x, U0 (f x) <-> U x.
Local Notation W := (@allard_local_similarity R n m 1 a U U0 admissible V).
Local Notation Va := (allard_local_to_ambient V).
Local Notation Wa := (allard_local_to_ambient W).
Local Notation B := (@metric_closed_ball R X).
Local Notation BN := (@metric_closed_ball R XN).

Theorem mk2_9_6_translate_squared_tilt (r : R) :
  allard_local_varifold V -> mk2_squared_tilt T Wa (B 0 r) = mk2_squared_tilt T Va (B a r).
Proof.
move=> [measure_V radon_V].
have ambient_W : Wa = measure_pushforward fs Va.
  apply: funext=> S.
  rewrite /allard_local_to_ambient /allard_local_similarity /measure_scale /measure_pushforward expr1n mul1e.
  have sets : (@allard_local_similarity_map R n m 1 a U U0 admissible) @^-1`
      ((set_val : Loc U0 -> GB) @^-1` S) = (set_val : Loc U -> GB) @^-1` (fs @^-1` S).
    apply/seteqP; split=> z.
    - change (S (set_val (@allard_local_similarity_map R n m 1 a U U0 admissible z)) -> S (fs (set_val z))).
      by rewrite allard_local_similarity_mapE.
    change (S (fs (set_val z)) -> S (set_val (@allard_local_similarity_map R n m 1 a U U0 admissible z))).
    by rewrite allard_local_similarity_mapE.
  exact (congr1 V sets).
have map0 : f a = 0 by rewrite /allard_similarity subrr scaler0.
have balls x s : BN x s = B x s.
  by apply/seteqP; split=> y; rewrite /metric_closed_ball /mkset real_norm_metric_distanceE inner_metric_distanceE.
have base_eq : f @^-1` B 0 r = B a r.
  have scaled := @allard_similarity_closed_ball R n 1 a ltr01 a r.
  by rewrite mul1r map0 !balls in scaled.
have fibre_eq : fs @^-1` (pi @^-1` B 0 r) = pi @^-1` B a r.
  by change (pi @^-1` (f @^-1` B 0 r) = pi @^-1` B a r); rewrite base_eq.
pose w := mk2_squared_tilt_weight T.
pose F := real_total_integrand w.
have is_Va := measure_pushforward_is_measure set_val measure_V.
have h_cont := @mk2_squared_tilt_weight_continuous R n m T.
have loc_cont : continuous (fun z : Loc U => (w (set_val z) : R^o)).
  by move=> z; exact: continuous_comp (@metric_subset_inclusion_continuous R GB (pi @^-1` U) z) (h_cont (set_val z)).
have local_measured := @continuous_radon_density_measurable R (Loc U) V measure_V radon_V _ loc_cont.
have composed : is_measure_measurable_function V (partial_function_precompose set_val F) := local_measured.
have measured_F := pushforward_function_measurable_from_composition composed.
have same : partial_function_precompose fs F = F.
  by [].
have measured_A : measure_measurable Va (fs @^-1` (pi @^-1` B 0 r)).
  rewrite fibre_eq; apply: pushforward_measurable_from_preimage.
  apply: (@borel_regular_borel_measurable R (Loc U) V measure_V (radon_borel_regular measure_V radon_V)).
  apply: (continuous_borel_preimage (@metric_subset_inclusion_continuous R GB (pi @^-1` U))).
  apply: (continuous_borel_preimage (@grassmann_bundle_point_continuous R n m)).
  exact: (closed_borel_set (@metric_closed_ball_closed R X a r)).
have nonnegative_F := @continuous_radon_density_nonnegative R GB Va is_Va w (fun z => sqr_ge0 _).
have transport := @nu_deformation_subset_pushforward_upper_integral R GB GB Va is_Va fs F (pi @^-1` B 0 r)
  measured_A (ltac:(by rewrite same)) (ltac:(by rewrite same)).
rewrite fibre_eq same in transport.
by rewrite /mk2_squared_tilt /measure_pushforward !(measure_with_density_laws _ _) ambient_W -/w -/F transport.
Qed.

End DecayTiltTranslation.
