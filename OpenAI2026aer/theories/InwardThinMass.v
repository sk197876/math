(** OpenAI (2026), Lemma 8.1. The thin signed mass for all unit multipliers. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import Bilinear Hom RealNormUP NormDifferentialUP NormHigherCurveDerivativeUP
  NormDifferentialLinear NormDifferentialLocal NormDifferentialDirectional
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialArithmetic
  ContinuousMultilinearUP ContinuousMultilinearSealed ScalarUnitCutoffUP
  ScalarUnitCutoffSealed ScalarUnitCutoffSmooth ScalarClassZeroMeasurable
  RealCurveDerivativeUP RealCurveDerivativeLaws RealCurvePolynomialDerivatives
  RealCurveDerivativeAlgebra RealMetricBackground NormMetric NormMetricScaleContinuity
  RealOpenIntervals NormDifferentialLocalMaximum ScalarCoefficients.
From Allard Require Import AllardRadialScalarRegularity AllardSliceProfile.
From OpenAI2026aer Require Import InwardCalculus.

From Federer Require Import TensorUP ProductInnerDifferential NormBilinearDifferentialAlgebra Hom InnerMetric InnerNorm InnerNormInequalities
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws NormDifferentialBilinearProduct
  NormDifferentialSubtraction NormDifferentialFiniteCalculus
  NormRegularityBilinear NormBoundedBilinearUP NormDifferentialScalarProduct
  NormDifferentialLocal
  NormBoundedLinearTopology MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact.
From OpenAI2026aer Require Import MeanCutoff MeanPrimitive RadiusSquare.
From Federer Require Import InnerNormTopologyAdapters.

From Federer Require Import MetricSubsetBackground FiniteCoordinates HomInner
  HomInnerCoordinates SmoothCompactSet EuclideanClosedSupportTubeNorm NormRegularityBilinear
  MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralUniqueness MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP SummableRealArithmetic SummableIncreasingLimits LatticeL1ApproximationLaws.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardOrthogonalProjectors AllardFirstVariation AllardFirstVariationScalarProduct
  AllardLocalVarifolds AllardLocalFirstVariation AllardRadialTranslation
  AllardLocalVarifoldSimilarity AllardCompactnessStatement.
From MK2 Require Import HeightClassOneStationarity.
From OpenAI2026aer Require Import StationaryTests.
From OpenAI2026aer Require Import LocalStationarity ProjectionMass.
From OpenAI2026aer Require Import RadialKernel RadialWeights PositivePower.
From Federer Require Import NormClassZeroTopology ScalarNormExtendedEmbedding
  EuclideanDistributionMeasureContext InnerNormedTopology RadonBorelRegularity
  MeasureSupport TopologicalProductMaps FiniteInnerPairingMeasurable.
From Allard Require Import AllardLocalLimitStationary AllardImageVarifoldMaps.
From OpenAI2026aer Require Import ProjectionMass BundleIntegrals BorelJacobian VariationContinuity.
From OpenAI2026aer Require Import WeightedStationarity.
From OpenAI2026aer Require Import BundleCut.
From OpenAI2026aer Require Import RadialField TubeStationarity.
From OpenAI2026aer Require Import TubeRadialIntegral.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormDifferentialLocal NormDifferentialDirectional
  NormDifferentialFiniteCalculus GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness InnerProductUP InnerProductLaws InnerNorm HomInner
  EuclideanHomOperator FiniteCoordinates TangentConeUP NormalConeUP
  EuclideanSubmanifoldUP InnerMetric.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.
From OpenAI2026aer Require Import NearestTube NearestDifferential TangentTensor
  OperatorCalculus TangentRegularity ShapeTrace LiftField LiftNormal
  TensorDerivative MeanField RelativeDerivative LiftCurvature TiltBlock
  ShapeInverse LiftBlocks LiftEstimate LiftPointwise.

From mathcomp Require Import realfun normedtype.
From Federer Require Import MetricSubsetBackground InnerNormedTopology RealMetricBackground
  MeasureUP MeasureBasic MeasureSupport MeasureIntegralUP MeasureSubsetIntegral
  SummableRealFunctionUP SummableRealArithmetic MeasurePushforward
  HausdorffMeasure HomSpaceTopology.
From Allard Require Import AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement
  AllardLocalFirstVariation AllardProjectionContinuity AllardImageVarifoldMaps.
From OpenAI2026aer Require Import TubeTilt CountIntegral ProjectionMass
  ReferenceWeight TubeJacobian ChartLocal BorelJacobian.
From OpenAI2026aer Require Import VariationContinuity ScaledVariation BundleIntegrals.
From Allard Require Import AllardFiniteMeanCurvature.
From OpenAI2026aer Require Import RadialProjection NormalFlux NormalTrace IntegralCauchy
  WeightIdentity WeightComparison NormalError.
From OpenAI2026aer Require Import NormalTest ProjectedRadius BaseDistance RadialShape.
From Federer Require Import RadonSupport.
From OpenAI2026aer Require Import TubeMoments.
From OpenAI2026aer Require Import RadialLift StressReplacement.

From Federer Require Import HomOperatorNorm.
From OpenAI2026aer Require Import TiltSpectrum ThinStress ThinWeight.

From OpenAI2026aer Require Import VariationTerms CurvedVariation MassExcess
  TiltDeviation NormalFrequency ScaledVariation HorizontalError ThinProjection ThinVariation.

From OpenAI2026aer Require Import ThinLift ThinRank.

From Allard Require Import AllardLocalIntegralDensity.
From OpenAI2026aer Require Import MassLinear ChartLocal ThinPairing.

From OpenAI2026aer Require Import ThinError ThinMass ThinCorrection.
From Federer Require Import NormCoordinateSystemUP.
From OpenAI2026aer Require Import InwardCollarDepth InwardCutoffProfile InwardDual
  InwardPoint InwardChartRadius InwardMultiplier InwardCorrection InwardContinuous.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardThinMass.
Variable R : realType.
Variable n : nat.
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation H := (Hom E R^o).
Variable m : nat.
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation T := (fun z : L => (set_val (inc z).2 : Hom E E)).
Variable V : set L -> \bar R.
Local Notation var0 := (@allard_local_total_first_variation R n m U V U = 0%E).
Local Notation int a b := (is_measure_integral V (real_total_integrand a) b%:E).
Variables (S K : set X) (k : R).
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Local Notation base := (fun z : L => P (pos z)).
Local Notation disp := (fun x : X => x-P x).
Local Notation dz := (fun z : L => disp (pos z)).
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Variables (W : set X) (s rho : X -> R) (u : X -> E).
Hypotheses (tube : @aer_nearest_tube R n m S U k)
  (dist : @aer_base_distance R n U m S W s rho u).
Local Notation surface := (aer_tube_manifold tube).
Variable F : E -> Hom E E.
Hypothesis dp : is_norm_class_one_field N N U P F.
Local Notation t := (fun x : X => s (P x)).
Local Notation bdist := (fun x : X => rho (P x)).
Local Notation v := (fun x : X => F x (u (P x))).
Hypotheses (var : allard_local_varifold V)
  (proper : @aer_proper_on_support R n m U V P S)
  (ck : compact K) (ks : K `<=` S).
Variables (Xi : E -> Hom E (Hom E E)) (D0 : E -> Hom E E).
Hypotheses (stationary : var0) (mn : (m <= n)%N)
  (tensor : @aer_reference_tensor R n m S Xi)
  (high : @is_euclidean_submanifold R n m 3 S)
  (dh : @aer_tangential_derivative R n m S (aer_mean_field Xi) D0)
  (curv : @aer_tensor_derivative_bound R n S k Xi).
Local Notation E0 := (R_n R m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation GN0 := (inner_norm_real_norm hA).
Local Notation X0 := (inner_metric_space hA).
Variables (A : set X0) (phi : E -> E0) (psi : E0 -> E).
Hypotheses (chart : is_norm_coordinate_system GN GN0 S W A phi psi 2%N)
  (normal : @aer_inward_normal R m n A psi rho) (centre : A 0)
  (ow : open W) (kw : K `<=` W).
Variables (f df : R -> R) (M0 : R).
Hypothesis profile : aer_inward_profile f df M0.
Variables (p : nat) (q C : R).
Hypotheses (mp : (0 < m)%N) (p4 : (4 <= p)%N) (c1 : 1 <= C).
Local Notation nu := (measure_pushforward P mu).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation mass := (aer_mass_excess S nu Ha q).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation b z := (aer_radial_defect (inc z).2 (v (pos z))).
Local Notation wt := (@aer_tube_weight R n m S U Xi D0 true).
Local Notation lc := (@aer_horizontal_constant R m k).
Local Notation coeff := (aer_thin_coefficient k (4*k+lc)).
Local Notation w r z := (aer_phi p r (t (pos z))).
Local Notation thin r h y := (aer_inward_thin p r h f (s y)).
Local Notation bulk r h y := (aer_inward_bulk p r h f (s y)).
Local Notation dual r := (@aer_inward_bulk_bound R X S s r nu Ha q).
Local Notation ON := (@euclidean_operator_norm R n n).


(** Source for [aer_inward_thin_uniform]: blueprint eq:in:thinmass.
    Apply the first variation estimate to the actual tangent
    field in normal coordinates. The weighted bulk variation
    absorbs the divergence error without losing a full tilt term. *)
Theorem aer_inward_thin_uniform :
  exists t0 M : R, [ /\ 0 < t0 <= 1, 1 <= M &
    forall (r h a d E1 R1 Z1 : R) (g : X -> R),
      0 < r <= t0 -> 0 < h -> 8*h <= 1 -> 0 <= a -> 0 <= d -> d*r <= h^+2 ->
      0 <= E1 -> 0 <= R1 ->
      (forall y, S y -> ~ K y -> r^+2 <= s y) ->
      (forall x, U x -> measure_support mu x -> t x < r^+2 -> N (disp x) <= d*r) ->
      int (fun z => r^+2*(a*w r z*tilt z)) E1 ->
      int (fun z => a*aer_psi p r (t (pos z))*(bdist (pos z))^+2 * b z) R1 ->
      int (fun z => r^+2*(a*w r z*wt z)) Z1 ->
      dual r (fun y => a*r^+2*bulk r h y) (C*(E1+Z1)) ->
      aer_inward_unit r (fun x => g (psi x)) ->
      exists A1, mass (fun y => a*r^+2*(g y*thin r h y)) A1 /\
        `|A1| <= C*M*(coeff*h^+2*(E1+R1+Z1)) ].
Proof.
have p3 := leq_trans (erefl true : (3 <= 4)%N) p4.
have pp := leq_trans (erefl true : (1 <= 4)%N) p4.
have [t0 [M [range one solve]]] := @aer_inward_correction R m n S W A phi psi chart
  U s rho u surface dist normal centre ow f df M0 profile p mp p3.
have m0 := le_trans ler01 one.
have large : M <= C*M.
  by have le := ler_wpM2r m0 c1; rewrite mul1r in le.
exists t0,M; split=> //.
move=> r h a d E1 R1 Z1 g radius hp small an dn dh0 en rn far height ei ri zi bulk0 unit.
have [rp rt] := andP radius.
have r1 := le_trans rt (andP range).2.
have hn := ltW hp.
have hs : h <= 1 by lra.
have hs2 := exprn_ile1 2 hn hs.
have out y (sy : S y) (ny : ~ W y) : r^+2 <= s y.
  by apply: far=> // ky; apply: ny; exact: kw.
have [Y [DF [field tang zero estimates]]] := solve r h g radius hp small out unit.
have off y (sy : S y) (ny : ~ K y) := zero _ sy (far _ sy ny).
have cut := aer_inward_profile_cut profile.
have sign y (sy : S y) : 0 <= s y.
  case: (pselect (W y))=> wy.
  - by rewrite (aer_distance_square dist sy wy) sqr_ge0.
  exact (le_trans (sqr_ge0 r) (out y sy wy)).
have split0 y (sy : S y) := @aer_inward_split_bounds R p r h f (aer_mean_range cut) _ (sign y sy).
have weight y (sy : S y) (_ : W y) := (split0 y sy).1.
have active y (_ : S y) (_ : W y) (pos0 : 0 < thin r h y) :
    r^+2-s y <= 16*h^+2*s y.
  by have [_ le _] := @aer_inward_thin_support R p r h f rp hp small (aer_mean_inner cut)
    (fun t hi => (aer_mean_outer cut hi).1) _ pp pos0.
have wn y (sy : S y) := (andP (aer_phi_bounds p r (sign y sy))).1.
have grad y (sy : S y) (_ : W y) :
    ON (@aer_horizontal_test R n m S DF y) <= C*M*aer_phi p r (s y).
  exact (le_trans (aer_inward_at_derivative (estimates _ sy)) (ler_wpM2r (wn _ sy) large)).
have size y (sy : S y) (_ : W y) : N (Y y) <= C*M*h^+2*r*aer_phi p r (s y).
  exact (le_trans (aer_inward_at_value (estimates _ sy))
    (ler_wpM2r (wn _ sy) (ler_wpM2r (ltW rp) (ler_wpM2r (sqr_ge0 h) large)))).
have rank y (sy : S y) (_ : W y) : exists (b0 : R) (D1 : Hom E E),
    [ /\ `|b0| <= C*M*thin r h y,
      (forall v, D1 v = (b0*B (u y) v) *: u y) &
      ON (@aer_horizontal_test R n m S DF y-D1) <= C*M*h^+2*aer_phi p r (s y) ].
  have [b0 [D1 [val radial rem]]] := aer_inward_at_radial (estimates _ sy).
  have tn := (andP (split0 y sy).1).1.
  exists b0,D1; split=> //.
  - exact (le_trans val (ler_wpM2r tn large)).
  exact (le_trans rem (ler_wpM2r (wn _ sy) (ler_wpM2r (sqr_ge0 h) large))).
have cd := @aer_inward_divergence_continuous R m n S s surface r Y DF field.
have cg := @aer_inward_multiplier_continuous R m n S W A phi psi chart U s rho u dist
  normal r out g unit.
have ct := @aer_inward_thin_continuous R m n S W A phi psi chart U s rho u dist
  normal r rp out f df M0 profile p h p3.
have [A0 [ai bound]] := @aer_inward_cutoff_mass R X S s r nu Ha q p h (a*r^+2)
  M C (E1+Z1) (@aer_base_divergence R m n S DF) g (fun y => thin r h y)
  (fun y => bulk r h y) pp (andb_true_intro (conj hn hs)) (mulr_ge0 an (sqr_ge0 r))
  m0 bulk0 cd cg ct (fun y sy => (andP (split0 y sy).2).1)
  (fun y sy => aer_inward_at_divergence (estimates y sy)).
exact (@aer_thin_correction R n m U V S K k W s rho u tube dist F dp var proper ck ks
  p r a p4 rp d (h^+2) (fun y => thin r h y) Xi D0 DF Y (C*M)
  an (sqr_ge0 h) (le_trans m0 large) r1 dh0 height grad size weight active rank
  stationary mn tensor field off high dh curv tang q E1 R1 Z1 A0
  (fun y => a*r^+2*(g y*thin r h y)) dn hs2 en rn ei ri zi ai bound).
Qed.
End InwardThinMass.
