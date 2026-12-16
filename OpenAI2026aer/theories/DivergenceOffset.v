(** OpenAI (2026), Lemma 2.10. The coordinate divergence error
    can be estimated without differentiating the coordinate field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring realfun normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  TraceDefinition TraceCyclic HomInner HomInnerCoordinates HomInnerTrace
  OrthonormalFamilies FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound
  HomSpaceTopology NormCoordinateSystemUP NormCoordinateTangent ContinuousOperatorUP
  NormOperatorNormUP NormRegularityBilinear TangentConeUP EuclideanSubmanifoldUP
  NormDifferentialLocal MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP RadonCompactScalarIntegral MeasureRestriction MeasurePushforward
  RealSubsetIntegralGraph MeasureSubsetIntegral CompactSupportFunctionUP
  RealMetricBackground NormDifferentialFiniteCalculus NormalConeUP MetricSubsetBackground
  InnerNormedTopology MeasureSupport SummableRealArithmetic HausdorffMeasure
  SummableIncreasingLimits MeasureIntegralUniqueness RadonSupport MeasureAlmostBasic
  LatticeL1ApproximationLaws TopologicalProductMaps.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition AllardFiniteTangentProjector
  AllardFiniteSecondFundamentalForm AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation AllardProjectionContinuity
  AllardImageVarifoldMaps.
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
  WeightedLift HeightVectorBounds ShapeBound TubeStationarity.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section DivergenceOffset.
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
Variables (Q : G) (E M : J) (C : Hom V T) (l d : R).
Hypothesis metric : aer_horizontal_chart Q E l d M.
Hypotheses (fixed : forall v, P Q (M v) = M v) (inv : cancel M C).
Variables (Z : H) (D : Hom T T) (a : T) (DM : Hom T J).
Hypotheses (bound : forall v w, N (DM v w) <= d * l * NT v * NT w)
  (rule : forall v, Z (M v) = DM v a + M (D v)).

(** Source for [aer_chart_lower_order]: blueprint lt:heighttests,
    coordinate divergence in the horizontal test. The differential
    of the chart inverse occurs only on the tangent plane. *)
Lemma aer_chart_lower_order :
  ON (hom_comp (Z-hom_comp M (hom_comp D C)) (P Q)) <= 2*d*NT a.
Proof.
have dn := aer_horizontal_deviation metric.
have two := ler0n R 2.
have an := inner_norm_nonnegative hA a.
apply: (@hom_operator_norm_least R V V B B hB hB n _ basis _ _
  (mulr_ge0 (mulr_ge0 two dn) an))=> w.
have [v eqn] := aer_horizontal_range metric w.
have le : l*NT v <= 2*N w.
  apply: (le_trans (aer_horizontal_lower metric v)).
  by rewrite eqn; exact (ler_wpM2l two (aer_projected_length Q w)).
rewrite hom_compE -eqn (linB (hom_eval_linear _)) rule
  (hom_compE M) (hom_compE D) inv addrK.
apply: (le_trans (bound v a)).
rewrite -[d * l * NT v]mulrA.
apply: (le_trans (ler_wpM2r an (ler_wpM2l dn le))).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_chart_divergence_offset]: blueprint lt:heighttests.
    The principal term has exactly the trace of D. Only the
    derivative of the parametrisation contributes to the error. *)
Theorem aer_chart_divergence_offset :
  `|IP Z (P Q) - tr D| <= n%:R * (2*d*NT a).
Proof.
have trace0 := @aer_chart_trace R m n Q M C fixed inv D.
rewrite !trace_HomE in trace0.
rewrite trace_HomE -trace0 -(bilBl (inner_bilinear (hom_inner_productP hB hB basis)))
  (allard_2_3_5 (projection_grassmannP Q) _).2.
exact (le_trans (aer_ambient_trace_bound _) (ler_wpM2l (ler0n R n) aer_chart_lower_order)).
Qed.
End DivergenceOffset.
