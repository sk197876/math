(** OpenAI (2026), Section 5.3 and Lemma 6.2.
    Summability of the mixed flux. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring realfun normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialArithmetic NormDifferentialDirectional NormClassOneUP NormRegularity
  NormRegularityOperations InnerMetric InnerNorm InnerCauchy InnerNormInequalities
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness InnerProductUP
  InnerProductLaws TraceDefinition TraceCyclic HomInner HomInnerCoordinates HomInnerTrace
  OrthonormalFamilies FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound
  HomSpaceTopology NormCoordinateSystemUP NormCoordinateTangent ContinuousOperatorUP
  NormOperatorNormUP NormRegularityBilinear TangentConeUP EuclideanSubmanifoldUP
  NormDifferentialLocal MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP RadonCompactScalarIntegral MeasureRestriction MeasurePushforward
  RealSubsetIntegralGraph MeasureSubsetIntegral CompactSupportFunctionUP
  RealMetricBackground NormDifferentialFiniteCalculus NormalConeUP MetricSubsetBackground
  InnerNormedTopology MeasureSupport SummableRealArithmetic HausdorffMeasure
  SummableIncreasingLimits MeasureIntegralUniqueness RadonSupport MeasureAlmostBasic
  LatticeL1ApproximationLaws TopologicalProductMaps PushforwardMeasurableSets
  RealCurveDerivativeUP BorelRegularMeasureUP TopologicalBorel BorelFunctionBasic
  RadonBorelRegularity HausdorffClosedCoverAgreement MeasurableFunctionUP
  PartialFunctionUP PartialFunctionBasic BVCurveMeasurable.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition AllardFiniteTangentProjector
  AllardFiniteSecondFundamentalForm AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation AllardProjectionContinuity
  AllardImageVarifoldMaps AllardLocalWeightRegularity.
From OpenAI2026aer Require Import RadialProjection TiltBlock TiltSpectrum LiftBlocks
  GaussianKernel GaussianDifferentiation GaussianField GaussianTrace ChartTrace
  HorizontalFrame HorizontalChart HorizontalContraction GaussianCutoff GaussianHorizontal
  OperatorCalculus ChartCoordinates CoordinateGradient FieldLocalisation ShapeTrace
  VariationContinuity ParametricField TangentTensor TubeTilt MassExcess TotalVariation
  MassVariation GaussianCoordinates BundleCut ChartLocal ParametricDivergence
  GaussianProbes SignedTestError SignedChartAction NearestTube NearestDifferential
  TangentRegularity LiftField LiftNormal TensorDerivative MeanField RelativeDerivative
  LiftCurvature ShapeInverse LiftEstimate LiftPointwise CountIntegral ProjectionMass
  ReferenceWeight TubeJacobian BorelJacobian ScaledVariation BundleIntegrals
  VariationTerms LiftStationarity VariationError FlatTube CurvedVariation
  RadialContinuity SelectionChart GaussianDivergence GaussianGeometricError
  PatchLiftContinuity ChartPullback CompactPatchTest HeightCoordinates HeightFrame
  WeightedLift ShapeBound TubeStationarity HeightVectorBounds LiftOffset HeightGauge
  HeightFlux DivergenceOffset HorizontalComponents HorizontalRemainder RealIntegrals
  IntegralCauchy GaussianBundle GaussianBundleBounds GaussianIntegralBounds
  ProjectedBorel ChartVariation GaussianBalance GaussianStationarity GaussianAction
  GaussianMeasures CompactCoordinates HeightGaussianDerivative HeightGaussianMass
  FrameContinuity HeightHessian GaussianTransition GaussianTail
  HeightGaussianFlux HeightGaussianPairing GaussianHorizontalTail CutoffGradient
  HorizontalStationarity HorizontalHeightTest HorizontalHeight NormalFrame
  NormalNearest NormalChartInverse NormalBaseTest NormalVectorField NormalVariation
  NormalFlatTest HeightGaussianMoments HeightGaussianPatch HeightGaussianIntegral
  HeightGaussianCombination HeightGaussianIdentity MovingAction MovingActionRadius
  HeightAction ContactAction HeightGaussianAction HeightGaussianMoving ExcessWells
  ExcessWellsField ExcessWellsRate.
From Federer Require Import FiniteInnerPairingMeasurable.
From Federer Require Import RealCurveDerivativeLaws RealCurveDerivativeAlgebra.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.



Section ExcessChartMixed.
Variables (R : realType) (m n : nat).
Local Notation T := (R_n R m).
Local Notation V := (R_n R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation Y := (inner_metric_space hA).
Local Notation X := (inner_metric_space hB).
Local Notation H := (Hom V V).
Local Notation J := (Hom T V).
Local Notation basis := (@coordinate_basisP R n).
Local Notation G := (projection_grassmann R n m).
Local Notation P Q := (set_val (Q : G) : H).
Local Notation IP := (hom_inner hB hB basis).
Local Notation tr := (@trace_Hom R (real_two_nonzero R) T (Finite.clone 'I_m _)
  (@coordinate_basis R m) (@coordinate_basisP R m)).
Local Notation Tr := (@trace_Hom R (real_two_nonzero R) V (Finite.clone 'I_n _)
  (@coordinate_basis R n) basis).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation OT := (@euclidean_operator_norm R m m).
Variables (S W : set X) (A K : set Y) (phi : V -> T) (psi : T -> V)
  (C : V -> Hom V T) (M E : T -> J) (F : T -> Hom V T) (l d : R).
Local Notation OJ := (@euclidean_operator_norm R m n).
Local Notation GJ := (@euclidean_operator_norm_is_norm R m n).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Tan y := (norm_tangent_cone N S y).
Local Notation patch := (psi @` K).
Hypothesis geo : aer_gaussian_chart S W A K phi psi C M E F l d.
Local Notation chart := (aer_gaussian_coordinates geo).
Local Notation ck := (aer_gaussian_compact geo).
Local Notation ka := (aer_gaussian_domain geo).
Local Notation line := (real_line_metric R).
Local Notation probe := (@compactly_supported_continuous_functions R Y).
Variables (k : R) (U : set X) (tube : @aer_nearest_tube R n m S U k).
Local Notation surface := (aer_tube_manifold tube).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation base := (fun z : L => p (pos z)).
Local Notation plane := (fun z : L => (inc z).2).
Local Notation into := (fun z : L => @aer_tube_range R n m S U k tube (pos z) (set_valP z)).
Variables (Xi : V -> Hom V H) (D0 : V -> H) (curved : bool)
  (V0 : set L -> \bar R) (P0 : V -> H).
Hypothesis setting : aer_selection_tube k S Xi D0 curved V0 P0.
Local Notation weight := (@local_varifold_weight R n m U V0).
Local Notation nu := (measure_pushforward p weight).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation ref := (@aer_tube_weight R n m S U Xi D0 curved).
Local Notation en := (fun z => tilt z + ref z).
Local Notation int a b := (is_measure_integral V0 (real_total_integrand a) b%:E).
Local Notation back := (aer_chart_lift phi psi K).
Local Notation pull a := (fun z : L => back a (base z)).

Variable j : nat.
Local Notation Z0 := (R_n R j).
Local Notation hZ := (@euclidean_inner_productP R j).
Local Notation BZ := (@euclidean_inner_product R j).
Local Notation NZ := (inner_norm hZ).
Local Notation GZ := (inner_norm_real_norm hZ).
Local Notation ZH := (Hom V Z0).
Local Notation ZN := (@euclidean_operator_norm R n j).
Local Notation ZG := (@euclidean_operator_norm_is_norm R n j).
Local Notation ZV := (Hom Z0 V).
Local Notation oz := (@euclidean_operator_norm R j n).
Local Notation gz := (@euclidean_operator_norm_is_norm R j n).
Local Notation Nor y := (inner_normal_cone N B S y).
Variables (W0 : set X) (Z : V -> ZH) (DZ : V -> Hom V ZH) (C0 : R).
Hypotheses (sw : S `<=` W0) (dz : is_norm_class_one_field N ZN W0 Z DZ).
Local Notation height := (aer_height_coordinates S Z).
Local Notation disp := (fun x : V => x - p x).
Hypothesis gauge : aer_height_gauge S K psi l curved Z DZ C0.
Local Notation zeta := (aer_scaled_height S l Z).
Local Notation Q z := (P (plane z)).
Local Notation z0 := (fun z : L => disp (pos z)).

Local Notation val z := (zeta (pos z)).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation BT := (@euclidean_inner_product R m).
Local Notation point := (fun z : L => phi (base z)).
Local Notation Q0 z := (aer_tangent_plane surface (into z)).
Variables (x : Y) (h : R) (f eta : Y -> R) (df : T -> Hom T R^o).
Hypothesis cut : aer_chart_cutoff x K h f eta df.
Local Notation Gf s := (aer_local_gaussian x s f).
Local Notation Jf s := (aer_local_rate x s f).
Local Notation D := (@has_real_curve_derivative R).
Local Notation XZ := (inner_metric_space hZ).
Local Notation z0p := (fun z : L => (val z : XZ)).
Local Notation act := (@aer_height_action R [the topologicalType of L]
  [the topologicalType of XZ] V0).
Local Notation A0 := (fun s : R => act (pull (Gf s)) z0p).
Local Notation B0 := (fun s : R => act (pull (Jf s)) z0p).
Local Notation domain := (XZ * line)%type.
Local Notation cont := (fun h : domain -> line =>
  forall p : domain, 0 < p.2 -> h @ p --> h p).
Variable wells : seq Z0.
Variables a s : R.
Local Notation mg := (fun p : domain => (@aer_excess_moment R j p.2 wells p.1 : line)).
Local Notation mr := (fun p : domain => (@aer_excess_moment_rate R j p.2 wells p.1 : line)).
Local Notation G0 t := (@aer_excess_moment R j t wells).
Local Notation V1 t := (@aer_excess_moment_rate R j t wells).
Local Notation g t := (pull (Gf t)).
Local Notation rate z := (pull (Jf s) z*G0 s (val z) + g s z*(s*V1 s (val z))).
Local Notation vec := (@aer_excess_vector R j s wells).
Local Notation len := (fun y : Z0 => NZ (vec (l^-1 *: y))/s).
Local Notation sq := (fun y : XZ => (NZ (vec y)/s)^+2).
Local Notation M0 := (fun y : X => len (height y)).
Local Notation test := (fun y : X => back (Gf s) (p y)).
Hypotheses (uq : uniq wells) (an : 0 <= a) (sp : 0 < s).
Local Notation HN := (inner_metric_space (hom_inner_productP hB hB basis)).
Local Notation VZ := (inner_metric_space (hom_inner_productP hB hZ basis)).
Local Notation u := (aer_gaussian_direction x s).
Local Notation w0 z := (E (point z) (u (point z))).
Local Notation v z := (vec (val z)).
Local Notation q z := (Z (base z) (Q z (w0 z))).

(** Source for [aer_excess_moving_flux]: blueprint eq:pk:flux-lower.
    Positive flux corresponds to positive tilt. *)
Definition aer_excess_moving_flux z := a*(g s z*BZ (v z) (q z)/s).

Local Lemma excess_projection_continuous (w : L -> X) (cw : continuous w) :
    continuous (fun z => (Z (base z) (Q z (w z)) : XZ)).
Proof.
have cp := aer_base_continuous tube.
have cz : continuous (fun z : L => (Z (base z) : VZ)).
  move=> z A0 h0.
  have hz := aer_frame_continuous_at (norm_class_one_zero dz) (sw (into z)).
  exact (@cp z _ (hz A0 h0)).
have ct : continuous (fun z : L => (Q z : HN)).
  have ce : continuous inc := @metric_subset_inclusion_continuous R GB (pt @^-1` U).
  move=> z A0 h0.
  have pj := @metric_subset_inclusion_continuous R HN _ (inc z).2 A0 h0.
  have pl := @grassmann_bundle_plane_continuous R n m (inc z) _ pj.
  exact (ce z _ pl).
have proj : continuous (fun z : L => (Q z (w z) : X)).
  exact (@continuous_function_composition L (HN * X)%type X
    (fun z => ((Q z : HN),w z)) (fun p => (p.1 : Hom V V) p.2)
    (topological_pair_continuous ct cw)
    (@hom_evaluation_continuous R V V _ _ hB hB n _ basis)).
exact (@continuous_function_composition L (VZ * X)%type XZ
  (fun z => ((Z (base z) : VZ),(Q z (w z) : X))) (fun p => (p.1 : ZH) p.2)
  (topological_pair_continuous cz proj)
  (@hom_evaluation_continuous R V Z0 _ _ hB hZ n _ basis)).
Qed.

(** Source for [aer_excess_flux_integral]: blueprint
    eq:lt:height-gaussian and eq:pk:flux-lower.
    Extend the direction from the compact patch before
    projecting it onto the variable plane. *)
Theorem aer_excess_flux_integral :
    exists r : R, int aer_excess_moving_flux r.
Proof.
have [L1 [reg _]] := (@aer_excess_wells_field R j s sp wells uq).2.
have continuous0 : continuous (fun y : XZ => (vec y : XZ)).
  move=> y; exact (@aer_euclidean_class_continuous R j j setT vec y
    (norm_class_one_zero reg) I).
have cv := continuous_function_composition
  (aer_scaled_height_continuous geo tube setting sw dz gauge) continuous0.
destruct (aer_chart_direction_extension chart ck ka x s (aer_gaussian_neighbourhood geo)
  (aer_gaussian_frame_class geo)) as [w [cw same]].
have cont := @continuous_function_composition [the topologicalType of L] X X
  base w (aer_base_continuous tube) cw.
have cp := excess_projection_continuous cont.
pose b (z : L) := BZ (v z) (Z (base z) (Q z (w (base z)))).
have cb : continuous (b : L -> line).
  move=> z.
  have pair0 := topological_pair_continuous cv cp.
  exact (continuous_comp (pair0 z)
    (@inner_pairing_joint_continuous R Z0 BZ hZ
      (v z,Z (base z) (Q z (w (base z)))))).
have fo y (ny : ~ K y) := (aer_cutoff_outside cut ny).1.
have kg := aer_local_gaussian_test x s ck (aer_chart_cutoff_continuous cut) fo.
have off y (ny : ~ K y) : Gf s y = 0 by rewrite /aer_local_gaussian (fo _ ny) mul0r.
have [r ir] := aer_patch_bundle_weight geo tube setting kg.1 off cb.
have eqn : aer_excess_moving_flux = (fun z : L => (a/s)*(g s z*b z)).
  apply: funext=> z; case: (pselect (patch (base z)))=> pz.
  - have [y ky eqn] := pz.
    have ex : w (base z) = w0 z.
      by rewrite -eqn (same _ ky) (norm_coordinate_cancel chart (ka ky)).
    by rewrite /b /aer_excess_moving_flux ex; ring.
  by rewrite /aer_excess_moving_flux (aer_chart_lift_off _ _ pz) !mul0r !mulr0.
rewrite eqn.
exists (a/s*r); exact (real_total_integral_scale setting.2.2.2.2.2.1.1.1 (a/s) ir).
Qed.
End ExcessChartMixed.
