(** OpenAI (2026), Corollary 7.5, blueprint ce:constancy.
    The connected chart determines an ambient neighbourhood.
    Its surface patch is measurable and rectifiable. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness RealNormUP NormMetric TangentConeUP EuclideanSubmanifoldUP
  NormCoordinateSystemUP NormRegularity NormClassOneUP NormDifferentialUP FiniteCoordinates
  InnerNormTopologyAdapters EuclideanClosedSupportTubeNorm EuclideanDistributionMeasureContext
  EuclideanHomOperator EuclideanLinearJacobian HomInner NormRegularityOperations
  ContinuousOperatorUP EuclideanLebesgueDimensions HomInnerCoordinates
  HausdorffMeasure HausdorffClosedCoverAgreement BorelFamilyBasic
  PartialFunctionUP PartialFunctionBasic MetricSubsetBackground RealMetricBackground
  MeasureUP MeasureBasic MeasureRestriction MeasurePushforward MeasureScaleIntegral
  MeasureNullModification MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  BorelRegularMeasureUP TopologicalBorel MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalWeightRegularity
  AllardCompactnessStatement AllardLocalFirstVariation AllardBesicovitchMeasures
  AllardFiniteTangentProjector AllardFiniteMeanCurvature.
From OpenAI2026aer Require Import ChartCoordinates ChartIntegral CoordinateGradient
  ContainedWeight ChartConstancy.
From Federer Require Import NormOpenPreimage CompactLipschitzImageOrientation
  MeasureRectifiableSubset RectifiableSetUP EuclideanHausdorffLebesgue
  ClassOneDomainNullImage MetricDensities CurrentTangentDensityScale
  MeasureSupportLaws MeasureSupportUP.
From Allard Require Import AllardRectifiableVarifolds AllardRectifiableDensity AllardLocalIntegralDensity
  AllardLocalVarifoldRestriction AllardSetVarifold.
From OpenAI2026aer Require Import ContainedMinimality.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChartPatch.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation H := (Hom E V).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hA).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation ON := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation J := (@euclidean_linear_jacobian R m n m).
Local Notation NV := (inner_norm hB).
Local Notation GV := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hA).
Local Notation Y := (inner_metric_space hB).
Local Notation OI := (@euclidean_operator_norm R n m).
Local Notation GI := (@euclidean_operator_norm_is_norm R n m).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Variables (S W : set Y) (A : set X) (phi : V -> E) (psi : E -> V).
Hypothesis chart : is_norm_coordinate_system GV GN S W A phi psi 2%N.
Variables (C : V -> Hom V E) (M : E -> H).
Hypotheses (cc : norm_class GV GI W C 1%N) (cm : norm_class GN GO A M 1%N)
  (dc : forall y, W y -> has_norm_differential NV N W phi y (C y))
  (dm : forall x, A x -> has_norm_differential N NV A psi x (M x)).
Local Notation AX := (real_norm_metric_space GN).
Variable U : set Y.
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Variable nu : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U nu).
Hypotheses (surface : @is_euclidean_submanifold R n m 2 S)
  (mn : (m <= n)%N) (ou : open U) (integral : is_local_integral_varifold nu)
  (ow : open W) (wu : W `<=` U) (sub : W `&` measure_support mu `<=` S)
  (stationary : @allard_local_total_first_variation R n m U nu U = 0%E).
Variable P : set X.
Hypotheses (cp : compact P) (pa : P `<=` A).
Local Notation D := (psi @` P).
Local Notation rho := (measure_pushforward (phi : Y -> X) (measure_restrict mu D)).
Local Notation Ha := (@hausdorff_measure R Y m).
Variable B0 : set AX.
Variable z : E.
Hypotheses (ob : open B0) (connectedB : connected B0) (bz : B0 z) (bp : B0 `<=` P).
Local Notation O := (W `&` (phi @^-1` B0)).
Local Notation M0 := (psi @` B0).

(** Source for [aer_chart_patch]: blueprint ce:constancy,
    first paragraph. Cut the ambient chart by the inverse image of
    the smaller parameter domain. *)
Lemma aer_chart_patch :
  [ /\ @open [the topologicalType of Y] O, O `<=` W, O (psi z),
    M0 = S `&` O & M0 = D `&` O ].
Proof.
have ba := subset_trans bp pa.
have image : M0 = S `&` O.
  apply/seteqP; split.
  - move=> _ [x bx <-].
    have ax := ba _ bx.
    have [sy wy] := norm_coordinate_backward_membership chart ax.
    by split=> //; split=> //; rewrite /preimage /= (norm_coordinate_cancel chart ax).
  move=> y [sy [wy by']]; exists (phi y)=> //; exact: (norm_coordinate_base_inverse chart sy wy).
split.
- apply/(inner_norm_openP hB O).2.
  exact: (@norm_class_zero_open_preimage R V E NV N GV GN W B0 phi
    (norm_class_continuous (norm_coordinate_class_forward chart)) ob).
- by move=> y [].
- have : M0 (psi z) by exists z.
  by rewrite image; move=> [].
- exact image.
rewrite image; apply/seteqP; split.
- move=> y [sy [wy by']]; split; last by split.
  exists (phi y); first exact: bp.
  exact: (norm_coordinate_base_inverse chart sy wy).
by move=> y [[x px <-] hy]; split=> //; exact: (norm_coordinate_backward_membership chart (@pa _ px)).1.
Qed.

(** Source for [aer_chart_patch_rectifiable]: blueprint ce:constancy,
    first paragraph. The compact image contains the patch. *)
Lemma aer_chart_patch_rectifiable : @is_locally_rectifiable_set R n m M0.
Proof.
have [op _ _ _ patch] := aer_chart_patch.
have cd := aer_chart_compact_image chart cp pa.
have mh := @hausdorff_measure_is_measure R Y m.
split.
- apply: (borel_regular_borel_measurable mh (@hausdorff_measure_borel_regular R Y m)).
  rewrite patch.
  exact: (borel_family_binary_intersection (borel_sets_family Y)
    (closed_borel_set (compact_closed (@metric_hausdorff R Y) cd)) (open_borel_set op)).
have classp := norm_class_lower (leqnSn 1) (norm_coordinate_class_backward chart).
have [F [lip agree _]] := @aer_chart_lipschitz_representative R m n A P psi M classp dm cp pa.
have rect := @compact_lipschitz_image_measure_rectifiable R m n F P lip cp.
move=> K _; apply: measure_rectifiable_subset rect.
by move=> y [[x bx <-] _]; exists x; [exact: bp|rewrite agree //; exact: bp].
Qed.

(** Source for [aer_chart_patch_mass]: blueprint ce:constancy.
    Restriction of the measure identity to an ambient open set. *)
Theorem aer_chart_patch_mass :
  exists c : R, 0 <= c /\ forall Z : set Y, Z `<=` O ->
    mu Z = (c%:E * Ha (M0 `&` Z))%E.
Proof.
have [c [c0 law]] := aer_chart_constancy chart cm dc dm surface mn ou integral ow wu sub
  stationary cp pa ob connectedB bz bp.
have [_ _ _ patch _] := aer_chart_patch.
have mm := allard_local_weight_is_measure integral.1.
exists c; split=> // Z zo.
have same : mu Z = mu (M0 `&` Z).
  apply: (measure_null_modification_value mm (allard_support_complement_null mm))=> y inside.
  split; last by move=> [].
  move=> zy; have oy := zo _ zy; split=> //.
  rewrite patch; split=> //; apply: sub.
  split; first exact oy.1.
  exact: contrapT inside.
have rep : M0 `&` Z = psi @` (B0 `&` (psi @^-1` Z)).
  apply/seteqP; split.
  - by move=> y [[x bx <-] zy]; exists x.
  by move=> _ [x [bx zx] <-]; split=> //; exists x.
rewrite same rep; apply: law=> x [bx _]; exact bx.
Qed.
(** Source for [aer_chart_patch_positive]: blueprint ce:constancy.
    A neighbourhood of a point in the chart contains a part of the
    surface of positive Hausdorff measure. Otherwise the forward
    chart would send a null set onto a nonempty open set. *)
Lemma aer_chart_patch_positive (G0 : set Y) y :
  open G0 -> G0 y -> M0 y -> (0 < Ha (M0 `&` G0))%E.
Proof.
move=> og gy [x bx xy].
pose Z := B0 `&` (psi @^-1` G0).
have zx : Z x by split=> //; rewrite /preimage /= xy.
have oz : @open [the topologicalType of AX] Z.
  have eqn : Z = B0 `&` (A `&` (psi @^-1` G0)).
    by rewrite setIA (setIidl (subset_trans bp pa)).
  rewrite eqn; apply: openI ob _.
  exact: (@norm_class_zero_open_preimage R E V N NV GN GV A G0 psi
    (norm_class_continuous (norm_coordinate_class_backward chart)) ((inner_norm_openP hB G0).1 og)).
have mass := @euclidean_distribution_measure_open_positive R m Z x oz zx.
have image : phi @` (M0 `&` G0) = Z.
  apply/seteqP; split.
  - move=> _ [_ [[t bt <-] gt] <-].
    by rewrite (norm_coordinate_cancel chart (@pa _ (@bp _ bt))).
  move=> t [bt gt]; exists (psi t).
  - by split=> //; exists t.
  exact: (norm_coordinate_cancel chart (@pa _ (@bp _ bt))).
have mw : M0 `&` G0 `<=` W.
  by move=> _ [[t bt <-] _]; exact: (norm_coordinate_backward_membership chart (@pa _ (@bp _ bt))).2.
have mh := @hausdorff_measure_is_measure R Y m.
rewrite lt_neqAle eq_sym (measure_nonnegative mh _) andbT; apply/eqP=> null.
have cf := norm_class_lower (leqnSn 1) (norm_coordinate_class_forward chart).
have zero := @class_one_domain_hausdorff_null_image R n m m W (M0 `&` G0) phi
  ((@norm_class_firstP R V E NV N GV GN W phi).1 cf) mw null.
rewrite image (euclidean_hausdorff_spherical_lebesgue Z).1 in zero.
by rewrite zero ltxx in mass.
Qed.
End ChartPatch.
