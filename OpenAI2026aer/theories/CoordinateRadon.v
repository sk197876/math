(** OpenAI (2026), Corollary 7.5, blueprint ce:constancy.
    Finiteness of the measure on a compact part of a chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialDirectional
  InnerNorm InnerMetric InnerProductUP InnerProductLaws HomInner
  HomInnerCoordinates AdjointUP Adjoint OrthonormalFamilies TraceDefinition TraceCyclic
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates EuclideanHomOperator EuclideanLinearJacobian EuclideanLinearMaps
  TangentConeUP ScalarNormalizationRegularity NormDifferentialArithmetic NormDifferentialLinear.
From Federer Require Import NormCoordinateSystemUP NormCoordinateTangent
  ContinuousOperatorUP NormOperatorNormUP NormRegularityBilinear.
From OpenAI2026aer Require Import OperatorCalculus ChartJacobian.

From Federer Require Import NormDifferentialScalarProduct NormDifferentialLocal
  ProductInnerDifferential TraceDefinition.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann AllardFiniteTangentProjector
  AllardFiniteMeanCurvature.
From Federer Require Import EuclideanSubmanifoldUP EllipticScalarGradient.
From OpenAI2026aer Require Import ShapeTrace.
From MK2 Require Import HeightCurvatureSecondForm.
From Simon1983 Require Import ChartTangentDifferential WeightedCoordinateDivergence.
From OpenAI2026aer Require Import ChartCoordinates ChartTrace.

From Federer Require Import NormMetric NormClassOneDirectionalField SmoothCompactSet
  NormClassZeroTopology InnerNormTopologyAdapters EuclideanClosedSupportTubeNorm
  NormBoundedLinearTopology MetricSubsetBackground RealMetricBackground
  EuclideanDistributionMeasureContext ScalarClassZeroMeasurable.
From OpenAI2026aer Require Import BundleCut.
From OpenAI2026aer Require Import CoordinateTest.

From Federer Require Import MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
  MeasureNullModification MeasureIntegralUP MeasureIntegralAlmostEquality
  MeasureSupport MeasureAlmostUP MeasureAlmostBasic SummableRealFunctionUP
  PartialFunctionUP MeasureIntegralGraphEquivalence RestrictedIntegralIdentity
  RealSubsetIntegralGraph TopologicalBorel.
From Allard Require Import AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement
  AllardLocalFirstVariation AllardLocalWeightRegularity AllardBesicovitchMeasures.
From OpenAI2026aer Require Import ContainedWeight RealIntegrals CoordinateGradient.

From Federer Require Import CompactFiniteMeasurePushforward StructureEuclideanFiniteRadon
  ClassOneCompactGlobalLipschitzRepresentative BorelContinuousRegion BorelFunctionUP BorelRegularMeasureUP
  RadonMeasureUP RadonBorelRegularity MeasureDensity MeasureDensityUP MeasureDensityNonnegativeTotal
  RealFiniteDensityIntegral RealTotalCharacteristicBounds CountablyFiniteDensityBorel
  StieltjesDaniellIntegral PartialFunctionBasic MeasurableFunctionUP
  FiniteNormEquivalence RadonProperPushforward.
From OpenAI2026aer Require Import WeightedImage.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section CoordinateRadon.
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
Local Notation tr := (@trace_Hom R (euclidean_two_nonzero R) E _
  (@coordinate_basis R m) (@coordinate_basisP R m)).
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).

Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation a := (fun x => J (M x)).
Local Notation AX := (real_norm_metric_space GN).
Local Notation AY := (real_norm_metric_space GV).
Local Notation gradient := (@elliptic_scalar_gradient R m setT).
Local Notation line := (real_line_metric R).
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

(** Source for [aer_chart_weight_regular]: blueprint ce:constancy,
    first paragraph. Work with the restriction over the compact
    image of P. A global representative of the forward chart
    gives the same image measure. *)
Theorem aer_chart_weight_regular :
  [ /\ is_measure rho, is_borel_regular_measure rho,
    (rho setT < +oo)%E & is_radon_measure rho ].
Proof.
have mm := allard_local_weight_is_measure integral.1.
have bm := allard_local_weight_borel_regular ou integral.1.
have cd := aer_chart_compact_image chart cp pa.
have dw : D `<=` W.
  by move=> _ [x px <-]; exact: (norm_coordinate_backward_membership chart (@pa _ px)).2.
have du := subset_trans dw wu.
have [meas rad] := allard_3_1 (allard_local_base_cut_varifold integral.1 cd du).
have fd : (mu D < +oo)%E.
  by have := radon_compact_finite rad cd; rewrite allard_local_base_cut_weight setIid.
pose K := @Build_smooth_compact_set R V NV GV W D dw
  ((inner_norm_compact_topology_iff hB D).1 cd).
have cf := norm_class_lower (leqnSn 1) (norm_coordinate_class_forward chart).
have op y (wy : W y) := (norm_class_continuous cf wy).1.
have [p [O [_ [co [_ [lip [field [agree diff]]]]]]]] :=
  @class_one_compact_global_lipschitz_representative R n m W op K phi
    ((@norm_class_firstP R V E NV N GV GN W phi).1 cf).
have c : continuous (p : Y -> X).
  move=> y; exact: (@aer_euclidean_class_continuous R n m setT p y
    (norm_class_continuous ((@norm_class_firstP R V E NV N GV GN setT p).2 field)) I).
have same : rho = measure_pushforward (p : Y -> X) (measure_restrict mu D).
  apply: funext=> B0; rewrite /measure_pushforward /measure_restrict.
  congr (mu _); apply/seteqP; split=> y [dy hy]; split=> //;
    by move: hy; rewrite /preimage /= (agree y (co y dy)).
rewrite same.
have [mr [br fr]] := @compact_finite_continuous_pushforward R Y X mu mm bm D p
  (@metric_hausdorff R X) cd fd c.
by split=> //; exact: (structure_euclidean_finite_borel_radon mr br fr).
Qed.

(** Source for [aer_chart_weight_image]: blueprint ce:constancy.
    Inverting the forward chart on the image of P gives this
    identity on arbitrary subsets of P. *)
Lemma aer_chart_weight_image (B0 : set X) :
  B0 `<=` P -> rho B0 = mu (psi @` B0).
Proof.
move=> bp; rewrite /measure_pushforward /measure_restrict.
congr (mu _); apply/seteqP; split.
- move=> y [[x px <-] hx].
  by exists x=> //; rewrite /preimage /= (norm_coordinate_cancel chart (@pa _ px)) in hx.
move=> _ [x bx <-]; split; first by exists x=> //; exact: bp.
by rewrite /preimage /= (norm_coordinate_cancel chart (@pa _ (bp _ bx))).
Qed.

(** Source for [aer_inverse_volume_weight]: blueprint
    lt:new-chart-volume. Extend the reciprocal by zero off P. *)
Definition aer_inverse_volume_weight (x : E) :=
  if pselect (P x) then (a x)^-1 else 0.

(** Source for [aer_inverse_volume_borel]: blueprint ce:constancy.
    The reciprocal is bounded on P by compactness. *)
Theorem aer_inverse_volume_borel :
  [ /\ is_borel_function (aer_inverse_volume_weight : X -> line),
    forall x, 0 <= aer_inverse_volume_weight x,
    forall x, P x -> aer_inverse_volume_weight x = (a x)^-1 &
    exists C0 : R, 0 <= C0 /\ forall x, `|aer_inverse_volume_weight x| <= C0 ].
Proof.
have positive := @aer_chart_volume_positive R m n S W A phi psi chart C M dc dm.
have ca := @aer_chart_volume_class R m n S W A phi psi chart C M cm dc dm.
have nz x (ax : A x) : a x != 0 := lt0r_neq0 (@positive x ax).
have ci := @norm_class_compose_on R E R^o R^o N abs abs GN GA GA A _ a
  (fun t => t^-1) 1 nz ca (scalar_reciprocal_norm_class R 1).
pose b x := (a x)^-1.
have atP x (px : P x) : {for x, continuous (b : X -> line)}.
  exact: (@aer_scalar_continuous_at R m A b x (norm_class_continuous ci) (@pa _ px)).
split.
- exact (@borel_continuous_region_extension X line P b 0
    (closed_borel_set (compact_closed (@metric_hausdorff R X) cp)) atP).
- move=> x; rewrite /aer_inverse_volume_weight; case: pselect=> // px.
  by rewrite invr_ge0; exact: ltW (@positive _ (@pa _ px)).
- by move=> x px; rewrite /aer_inverse_volume_weight; case: pselect.
have cb : {within P, continuous (b : X -> line)}.
  by apply: continuous_in_subspaceT=> x px; exact: atP _ (set_mem px).
have [C0 bound] := @compact_real_bounded R (b @` P) (continuous_compact cb cp).
exists (Num.max 0 C0); split; first by rewrite le_max lexx.
move=> x; rewrite /aer_inverse_volume_weight; case: pselect=> px.
- by rewrite le_max (bound _ (imageP b px)) orbT.
by rewrite normr0 le_max lexx.
Qed.
End CoordinateRadon.
