(** OpenAI (2026), Section 5.3.
    Gaussian mass and charge on the coordinate patch. *)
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
  NormalFlatTest
  SeparationProjected SeparationBundle ExcessChartTail ContactCombination.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From Federer Require Import MeasureDensity FunctionLatticeUP.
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



Section ExcessChartAverages.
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

Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r patch)).
Local Notation proj w := (coord (measure_pushforward base
  (measure_with_density V0 (real_total_integrand w)))).
Local Notation val0 := (@radon_value R [the topologicalType of Y]).
Local Notation pos0 := (positive_function_lattice probe).

(** Source for [aer_excess_chart_mass]: blueprint
    eq:ex:moment-derivative and eq:ex:radial-bound.
    Properness is needed only for a compactly supported
    base test on the given patch. *)
Lemma aer_excess_chart_mass (a : Y -> line) :
    continuous a -> (forall y, ~ K y -> a y = 0) ->
    int (pull a) (val0 (coord nu) a).
Proof.
move=> ca off.
have [r ir] := aer_patch_bundle_weight geo tube setting ca off
  (@cst_continuous L line 1).
have it : int (pull a) r.
  move: ir; congr (is_measure_integral _ (real_total_integrand _) _).
  by apply: funext=> z; rewrite mulr1.
have [mm _ bm _] := aer_gaussian_measurable_patch geo tube setting.
have lp := @aer_real_pushforward R L V0 setting.2.2.2.2.2.1.1.1 X base (back a) r it.
by rewrite (radon_valueP (aer_chart_lift_integral mm bm lp)).
Qed.

Variables (x : Y) (t s h : R) (f eta : Y -> R) (df : T -> Hom T R^o).
Hypotheses (sp : 0 < s) (cut : aer_chart_cutoff x K h f eta df).
Local Notation gg := (aer_local_gaussian x s f).
Local Notation high := (@aer_excess_outer_weight R m x t s f).
Local Notation bulk := (aer_gaussian_weight x s f).
Local Notation edge := (aer_gaussian_weight x s eta).
Local Notation z0 y := (aer_gaussian_direction x s y).
Local Notation rad z := (aer_radial_defect (plane z)
  (E (phi (base z)) (z0 (phi (base z))))).
Local Notation energy w := (val0 (proj tilt) w+val0 (proj ref) w).

(** Source for [aer_excess_chart_averages]: blueprint
    eq:ex:moment-derivative and eq:ex:radial-bound.
    The values of the two tail integrals are the projected
    masses. The terms weighted by the energy use the sum
    of the projected tilt and the projected reference weight. *)
Theorem aer_excess_chart_averages :
    int (fun z => pull gg z*tilt z) (val0 (proj tilt) gg) /\
    int (fun z => pull bulk z*en z) (energy bulk) /\
    int (fun z => pull edge z*en z) (energy edge) /\
    int (pull high) (val0 (coord nu) high) /\
    int (pull edge) (val0 (coord nu) edge).
Proof.
have cf := aer_chart_cutoff_continuous cut.
have fo y (ny : ~ K y) := (aer_cutoff_outside cut ny).1.
have eo y (ny : ~ K y) := (aer_cutoff_outside cut ny).2.
have kg := aer_local_gaussian_test x s ck cf fo.
have kw := aer_gaussian_weight_test x ck cf fo sp.
have ke := aer_gaussian_weight_test x ck (aer_cutoff_envelope cut) eo sp.
have wo y (ny : ~ K y) : bulk y = 0.
  by rewrite /aer_gaussian_weight /aer_local_gaussian (fo _ ny) !mul0r.
have toff y (ny : ~ K y) : edge y = 0.
  by rewrite /aer_gaussian_weight /aer_local_gaussian (eo _ ny) !mul0r.
destruct (aer_gaussian_bundle_integrals geo tube setting sp cut)
  as [v [z [u [w [iv _ _ iu iw]]]]].
rewrite (aer_separation_tilt geo setting kg.1 iv)
  (aer_separation_bundle geo setting kw.1 wo iu)
  (aer_separation_bundle geo setting ke.1 toff iw).
split=> //; split=> //; split=> //; split; last exact (aer_excess_chart_mass ke.1 toff).
apply: aer_excess_chart_mass.
- have ch := aer_local_gaussian_test x (2*s) ck cf fo.
  move=> y; rewrite /high /aer_excess_outer_weight.
  exact (@continuousM R Y (fun _ => _) _ y (@cst_continuous Y line _ y) (ch.1 y)).
by move=> y ny; rewrite /high /aer_excess_outer_weight /aer_local_gaussian
  (fo _ ny) mul0r mulr0.
Qed.

Variable rho : set Y -> \bar R.
Hypotheses (mr : is_measure rho) (rr : is_radon_measure rho)
  (mp : is_measure (proj tilt)) (rp : is_radon_measure (proj tilt))
  (mq : is_measure (proj ref)) (rq : is_radon_measure (proj ref)).
Local Notation total := (@aer_contact_total R Y rho (proj tilt) (proj ref)).

(** Source for [aer_excess_chart_charges]: blueprint
    eq:ex:moment-derivative. The same charge bounds
    the two projected energy integrals. *)
Theorem aer_excess_chart_charges :
    energy bulk <= val0 total bulk /\ energy edge <= val0 total edge.
Proof.
have bound w (pw : pos0 w) : energy w <= val0 total w.
  rewrite (@aer_contact_total_test R Y rho (proj tilt) (proj ref)
    mr rr mp rp mq rq w pw) -addrA lerDr.
  exact (radon_value_nonnegative mr rr pw.1 pw.2).
split; apply: bound; split.
- exact (aer_gaussian_weight_test x ck (aer_chart_cutoff_continuous cut)
    (fun z h0 => (aer_cutoff_outside cut h0).1) sp).
- by move=> y; exact (aer_gaussian_weight_nonnegative x sp
    (andP (aer_cutoff_values cut y)).1).
- exact (aer_gaussian_weight_test x ck (aer_cutoff_envelope cut)
    (fun z h0 => (aer_cutoff_outside cut h0).2) sp).
by move=> y; exact (aer_gaussian_weight_nonnegative x sp (aer_cutoff_positive cut y)).
Qed.
End ExcessChartAverages.
