(** OpenAI (2026), Lemma 8.1. The vertical restriction over the new base. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm.
From MK2 Require Import HeightProjectorPairings.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral.

From Federer Require Import MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic.
From Allard Require Import AllardLocalVarifolds AllardCompactnessStatement.
From OpenAI2026aer Require Import LocalArea FibreCount ImageComparison.
From OpenAI2026aer Require Import ReferenceWeight TubeComparison.
From Federer Require Import MeasureIntegralAlmostEquality RealSubsetIntegralGraph MeasureSubsetIntegral
  PartialZeroExtension MeasureIntegralGraphEquivalence MeasureAlmostUP MeasureAlmostBasic
  MeasureBasic CompactMaximum SubmanifoldBorel StieltjesDaniellIntegral
  PartialFunctionUP MeasureRestriction BorelFamilyBasic BorelFunctionBasic.
From OpenAI2026aer Require Import DensityCount CountAgreement TubeDensityArea.

From Federer Require Import PushforwardMeasurableSets.
From OpenAI2026aer Require Import WeightedImage DensityComparison.
From OpenAI2026aer Require Import ScalarError.
From Federer Require Import RealNormUP NormMetric EuclideanHomOperator
  EuclideanLinearJacobian NormCoordinateSystemUP InnerNormInequalities
  BorelRegularMeasureUP RadonMeasureUP EuclideanDistributionMeasureContext.
From OpenAI2026aer Require Import CoordinateGradient CoordinateTest CompactCoordinates
  ReferenceArea ChartPullback ChartCount ScalarArea ScalarTests ProjectedRadon ProjectedComparison.
From OpenAI2026aer Require Import ProjectedArea FibreEntries DensityEntries WeightedFormula.

From Federer Require Import EuclideanLebesgueDimensions BorelFiniteRealProduct
  SummableRealFunctionUP.
From OpenAI2026aer Require Import WeightedChart ScalarReciprocal ScaledPatch.

From Federer Require Import MetricClosedBalls EuclideanClosedBallCompact MeasureIntegralUniqueness.
From Allard Require Import AllardLocalFirstVariation.
From OpenAI2026aer Require Import LiftCurvature RealIntegrals CountGradient BundleCut
  PotentialProfile ScalarFrame ScalarField ScalarTrace ScalarCurvature ScalarMetric
  ScalarFactors WeightedDivision MultiplierBounds MultiplierLength MultiplierVariation
  GradientRow GradientData CountAction CountPotential CountUniform PotentialWeakSum
  MultiplierScale MultiplierGradient MultiplierOscillation.
From Federer Require Import MeasureScaleIntegral.
From Allard Require Import AllardSliceProfile.
From OpenAI2026aer Require Import HeightFrame HeightComposition SmoothHalfline
  FibrePositions FibreOscillation TransitionWidth ScalarVolume RankConcentration FibreMatching FibreSelection ScalarOrder.

From Federer Require Import EuclideanBallVolume RegularMeasureUP MeasureFiniteUnionBound.
From OpenAI2026aer Require Import FibreTests MajoritySelection MajorityVolume
  ScalarSelection ListMatching ConfigurationConstants ConfigurationChart HeightCoordinates
  ScalarMass ConfigurationVolume ConfigurationFrame ConfigurationFibre.

From Federer Require Import MeasureSupport MeasureBinaryAddition CoveringFamilyUP.
From OpenAI2026aer Require Import ConfigurationMajority ConfigurationSupport PhysicalOrder
  ScalarPropagation NormalList DescentPatch DescentGeometry SelectionChart SelectionLaws SelectionBounds SelectionInterior CountThreshold SelectionThreshold.

From Federer Require Import FiniteNormEquivalence NormClassZeroTopology BorelContinuousRegion.
From Allard Require Import AllardLocalWeightRegularity.
From OpenAI2026aer Require Import SelectionStep BorelJacobian
  SelectionMeasure SelectionRoot SelectionRefined ConfigurationPowers
  SelectionInteger ConfigurationEstimates LocalConfiguration
  BaseDilation DilationBall DilationJacobian DilationMetric DilationChart DilationRoom DilationFamily
  DescentEstimates DescentTail DescentScale DescentBranch
  DescentExponent DescentRoot ConfigurationRefinement.
From Federer Require Import RealPower.

From Federer Require Import RadonBorelRegularity MetricClosedBalls
  MeasureScaleBorelRegular RealExponentialUP RealExponentialSealed.
From OpenAI2026aer Require Import MassVariation TotalVariation DilationVariation
  DilationMeasure CoordinateBorel GaussianRadius GaussianKernel GaussianCover.

From OpenAI2026aer Require Import PatchVariation ChartVariation.
From mathcomp Require Import finmap cardinality.

From Federer Require Import TangentConeLocal NormDifferentialLocal NormLinearDomainLaws
  NormClassOneRestriction NormBoundedLinearTopology InnerNearestUP.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From Federer1959 Require Import NearestPointDisplacements NearestPointContinuity.
From OpenAI2026aer Require Import ChartRestriction BorelJacobian RelativeDerivative.

From Allard Require Import AllardLocalVarifoldOpenRestriction.
From OpenAI2026aer Require Import InwardOpenSurface OpenTube TiltBlock TubeJacobian
  ReferenceWeight TubeTilt ShapeTrace.

From Federer Require Import RealSubsetIntegralGraph RestrictedIntegralIdentity.
From OpenAI2026aer Require Import NormalTrace ChartVariation ProjectedComparison.
From Allard Require Import AllardFiniteTangentProjector AllardLocalLimitStationary
  AllardLocalIntegralDensity.
From Federer Require Import TangentConeUP.

From OpenAI2026aer Require Import LiftCurvature HeightCalculus.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardVerticalTube.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Jac := (@euclidean_linear_jacobian R m n m).
Variables (S U : set X) (k k1 : R).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation z := (fun x : X => x-p x).
Local Notation O := (U `&` [set x | 2*k1*N (z x) < 1]).
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation L0 := (@metric_subset R GB (pt @^-1` O)).
Local Notation pos := (fun v : L => pt (set_val v)).
Local Notation pos0 := (fun v : L0 => pt (set_val v)).
Hypotheses (tube : @aer_nearest_tube R n m S U k) (kp : 0 < k1) (kk : k <= k1).
Variable V : set L -> \bar R.
Local Notation V0 := (@allard_local_open_restrict R n m U O V).
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation mu0 := (@local_varifold_weight R n m O V0).
Local Notation carrier := (U `&` measure_support mu).
Local Notation carrier0 := (O `&` measure_support mu0).
Variables (Xi : E -> J) (D : E -> H) (curved : bool) (P : E -> H).
Hypothesis geo : aer_selection_tube k S Xi D curved V P.
Variables (b : R).
Hypotheses (small : 2*k1*b < 1) (height : forall x, carrier x -> N (z x) <= b).


(** Source for [aer_inward_vertical_open]: blueprint eq:st:thin
    and eq:in:bulksigned. Increasing the chart constant may require
    a smaller open tube, even over the same base. *)
Lemma aer_inward_vertical_open : open O.
Proof.
have [F [G [_ dz _]]] := aer_displacement_field tube.
have pos := mulr_gt0 (ltr0n R 2) kp.
rewrite openE=> x [ux sx].
have ball y : 2*k1*N (z y) < 1 <-> @metric_open_ball R X 0 (1/(2*k1)) (z y).
  rewrite /metric_open_ball /= inner_metric_distanceE sub0r inner_normN ltr_pdivlMr //.
  by rewrite mulrC.
have near := open_nbhs_nbhs (conj (@metric_open_ball_open R X 0 (1/(2*k1))) ((ball x).1 sx)).
have stay := @aer_class_one_continuous_at R n U z G dz x ux _ near.
apply: (filterS _ (filterI (open_nbhs_nbhs (conj (aer_tube_open tube) ux)) stay)).
by move=> y [uy ny]; split=> //; exact ((ball y).2 ny).
Qed.

(** Source for [aer_inward_vertical_tube]: blueprint eq:st:curvature
    and eq:st:thin. The projection and the base remain unchanged. *)
Theorem aer_inward_vertical_tube : @aer_nearest_tube R n m S O k1.
Proof.
constructor.
- exact (aer_tube_manifold tube).
- exact (ltW kp).
- move=> y sy f form; exact (le_trans (aer_tube_form tube sy form)
    (ltac:(by rewrite lee_fin) : (k%:E <= k1%:E)%E)).
- exact aer_inward_vertical_open.
- by move=> y [uy _]; exact (aer_tube_unique tube uy).
- by move=> y [uy _]; exact (aer_tube_range tube uy).
by move=> y [_ sy]; exact (ltW sy).
Qed.

(** Source for [aer_inward_vertical_inside]: blueprint eq:st:gamma.
    The height is small enough on the whole relative support. *)
Lemma aer_inward_vertical_inside : carrier `<=` O.
Proof.
move=> x cx; split; first exact cx.1.
exact (le_lt_trans (ler_wpM2l (ltW (mulr_gt0 (ltr0n R 2) kp)) (@height x cx)) small).
Qed.

(** Source for [aer_inward_vertical_weight]: blueprint eq:st:proper.
    Removing the outer part of the tube removes no mass. *)
Theorem aer_inward_vertical_weight : mu0 = mu.
Proof.
have [_ [_ [_ [_ [_ [integral _]]]]]] := geo.
apply: funext=> A.
rewrite allard_local_open_restrict_weight.
rewrite (@aer_weight_on_support R n m U V integral.1 (A `&` O)).
rewrite (@aer_weight_on_support R n m U V integral.1 A).
congr mu; apply/seteqP; split=> x.
- by move=> [cx [ax _]].
by move=> [cx ax]; split=> //; split=> //; exact (@aer_inward_vertical_inside _ cx).
Qed.

(** Source for [aer_inward_vertical_carrier]: blueprint eq:st:proper.
    The supports here are relative to the respective tubes. *)
Lemma aer_inward_vertical_carrier : carrier0 = carrier.
Proof.
rewrite aer_inward_vertical_weight.
apply/seteqP; split=> x.
- by move=> [[ux _] sx].
by move=> cx; exact (conj (@aer_inward_vertical_inside _ cx) cx.2).
Qed.

(** Source for [aer_inward_vertical_selection]: blueprint eq:in:bulksigned.
    Restrict stationarity to the smaller open set and enlarge
    the curvature bounds. Properness follows from the unchanged
    relative support. *)
Theorem aer_inward_vertical_selection :
  aer_selection_tube k1 S Xi D curved V0 P.
Proof.
have [smooth [tensor [dh [flat [curv [integral [zero [proper diff]]]]]]]] := geo.
have [i station] := @aer_open_integral_stationary R n m U O V (@subIsetl X U _)
  aer_inward_vertical_open integral zero.
split=> //; split=> //; split=> //; split=> //; split.
- move=> W g y F sy agree dg v tv u w.
  apply: (le_trans (curv W g y F sy agree dg v tv u w)).
  apply: (ler_wpM2r (inner_norm_nonnegative hB w)).
  apply: (ler_wpM2r (inner_norm_nonnegative hB u)).
  apply: (ler_wpM2r (inner_norm_nonnegative hB v)).
  exact (lerXn2r 2 (aer_tube_curvature tube) (ltW kp) kk).
split=> //; split=> //; split.
- by move=> K ck ks; rewrite aer_inward_vertical_carrier; exact (proper K ck ks).
have inside x (ox : O x) := (norm_domain_interior_neighbourhood GN O x).2
  (open_nbhs_nbhs (conj aer_inward_vertical_open ox)).
exact (norm_class_one_field_open_restriction (@subIsetl X U _) inside diff).
Qed.
End InwardVerticalTube.
