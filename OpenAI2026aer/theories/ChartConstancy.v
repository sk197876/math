(** OpenAI (2026), Corollary 7.5, blueprint ce:constancy.
    A single constant on a connected open subset of the parameter space. *)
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

From Federer Require Import CountablyMeasurableBasic DerivationIntegral
  BorelFunctionBasic BVCurveMeasurable MeasureIntegralUniqueness MeasureFiniteClosure
  RadonProperPushforward EuclideanLebesgueDimensions
  ScalarIntegralDistribution RadonMeasureUP.
From Allard Require Import AllardTangentialTestConstancy AllardTangentialMeasureConstancy
  AllardFlatCoordinatesMeasure.
From Federer Require Import CompactSupportFunctionUP MeasureSplit IsotropyGroupTopology.
From Allard Require Import AllardWeakTopology AllardFirstVariationFunctional.

From Federer Require Import MeasureScaleIntegral LatticeL1ApproximationLaws
  CharacteristicFunctionUP CharacteristicFunctionSealed PartialZeroExtension
  MeasureSubsetIntegral InjectiveAreaMass EuclideanJacobianMeasurable HausdorffMeasure
  HausdorffClosedCoverAgreement EuclideanLebesgueCompactInner BorelFamilyBasic.
From OpenAI2026aer Require Import ChartIntegral.
From OpenAI2026aer Require Import CoordinateDensity CoordinateWeight CoordinateRadon CoordinateMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ChartConstancy.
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
Local Notation Ha := (@hausdorff_measure R Y m).
Variable B0 : set AX.
Variable z : E.
Hypotheses (ob : open B0) (connectedB : connected B0) (bz : B0 z) (bp : B0 `<=` P).

(** Source for [aer_chart_constancy_borel]: blueprint ce:constancy.
    First compare the measures on Borel sets. The volume factor
    occurs inversely in the test and directly in the area formula. *)
Lemma aer_chart_constancy_borel :
  exists c : R, 0 <= c /\ forall Z : set X, borel_set Z -> Z `<=` B0 ->
    rho Z = (c%:E * Ha (psi @` Z))%E.
Proof.
have [mr _ fr rad] := aer_chart_weight_regular chart ou integral wu cp pa.
have [bw w0 inv bound] := aer_inverse_volume_borel chart cm dc dm cp pa.
pose w := @aer_inverse_volume_weight R m n M P.
have [c [c0 law]] := aer_coordinate_density_constant mr rad bw w0 fr bound ob connectedB bz
  (fun K f ck kb cf off v => aer_chart_weight_stationarity chart cm dc dm surface mn ou integral
    ow wu sub stationary cp pa v inv ck (subset_trans kb bp) cf off).
exists c; split=> // Z bZ zb.
have zp := subset_trans zb bp.
have area := aer_chart_subset_area chart dm cp pa bZ zp.
have ca := aer_chart_volume_class chart cm dc dm.
have pos := aer_chart_volume_positive chart dc dm.
apply: (@aer_recover_volume R m rho mr rad w bw w0 B0 Z c a _ c0 bZ zb law _ _ area).
- move=> x zx.
  exact: (@aer_scalar_continuous_at R m A a x (norm_class_continuous ca) (@pa _ (zp _ zx))).
move=> x zx; rewrite /w (inv x (zp _ zx)) mulfV //.
exact: (lt0r_neq0 (pos x (@pa _ (zp _ zx)))).
Qed.

(** Source for [aer_chart_constancy]: blueprint ce:constancy.
    Intersect a Borel cover in the parameter space with the inverse
    image of a Borel cover of the corresponding part of the surface.
    Each cover preserves the respective measure. *)
Theorem aer_chart_constancy :
  exists c : R, 0 <= c /\ forall Z : set X, Z `<=` B0 ->
    mu (psi @` Z) = (c%:E * Ha (psi @` Z))%E.
Proof.
have [c [c0 law]] := aer_chart_constancy_borel.
have [mr br _ _] := aer_chart_weight_regular chart ou integral wu cp pa.
have mh := @hausdorff_measure_is_measure R Y m.
have bh := @hausdorff_measure_borel_regular R Y m.
have openB : @open [the topologicalType of X] B0 := (inner_norm_openP hA B0).2 ob.
have bb := open_borel_set openB.
pose p x := if pselect (B0 x) then psi x else 0.
have bp' : is_borel_function (p : X -> Y).
  apply: (@borel_continuous_region_extension X Y B0 psi 0 bb)=> x bx.
  exact: (aer_euclidean_class_continuous (norm_class_continuous (norm_coordinate_class_backward chart))
    (@pa _ (@bp _ bx))).
have value x (bx : B0 x) : p x = psi x by rewrite /p; case: pselect.
exists c; split=> // Z zb.
have [D1 [zd [bd valD]]] := borel_regular_cover br Z.
have [D2 [im [bf valF]]] := borel_regular_cover bh (psi @` Z).
pose Z' := B0 `&` D1 `&` ((p : X -> Y) @^-1` D2).
have bz' : borel_set (Z' : set X).
  apply: (borel_family_binary_intersection (borel_sets_family X) _
    (borel_function_preimage bp' bf)).
  exact: (borel_family_binary_intersection (borel_sets_family X) bb bd).
have zz x (zx : Z x) : Z' x.
  split; first by split; [exact: zb|exact: zd].
  by rewrite /preimage /= (value x (zb _ zx)); apply: im; exists x.
have eqR : rho Z = rho Z'.
  apply/le_anti/andP; split; first exact: (@measure_mono R X rho mr Z Z' zz).
  by rewrite valD; apply: measure_mono=> // x [[_ dx] _].
have eqH : Ha (psi @` Z) = Ha (psi @` Z').
  apply/le_anti/andP; split.
  - by apply: measure_mono=> // _ [x zx <-]; exists x=> //; exact: zz.
  rewrite valF; apply: measure_mono=> // _ [x [[bx _] hx] <-].
  by rewrite -(value x bx).
rewrite -(aer_chart_weight_image chart nu pa (subset_trans zb bp)) eqR eqH.
by apply: law=> // x [[bx _] _].
Qed.
End ChartConstancy.
