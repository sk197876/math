(** OpenAI (2026), Lemma 8.1. Restriction of the varifold over a relatively open patch. *)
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
From Allard Require Import AllardFiniteTangentProjector.
From Federer Require Import TangentConeUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardOpenVarifold.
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
Variables (S U W : set X) (k : R).
Local Notation base := (S `&` W).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation q := (@federer1959_nearest_point R n (closure base)).
Local Notation O := (U `&` (p @^-1` W)).
Local Notation Tan := (norm_tangent_cone N).
Local Notation tau := (@allard_finite_tangent_projector R n m).
Hypotheses (tube : @aer_nearest_tube R n m S U k) (ow : open W).
Local Notation surface := (aer_tube_manifold tube).
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation L0 := (@metric_subset R GB (pt @^-1` O)).
Local Notation pos := (fun z : L => pt (set_val z)).
Local Notation pos0 := (fun z : L0 => pt (set_val z)).
Local Notation B0 := (@aer_inward_open_tube R n m S U W k tube ow).
Local Notation oo := (@aer_inward_open_domain R n m S U W k tube ow).
Local Notation nearest := (@aer_inward_open_nearest R n m S U W k tube).
Variable V : set L -> \bar R.
Local Notation V0 := (@allard_local_open_restrict R n m U O V).
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation mu0 := (@local_varifold_weight R n m O V0).
Local Notation nu := (measure_pushforward p mu).
Local Notation nu0 := (measure_pushforward q mu0).
Local Notation carrier := (U `&` measure_support mu).
Local Notation carrier0 := (O `&` measure_support mu0).
Variables (Xi : E -> J) (D : E -> H) (curved : bool) (P : E -> H).
Hypothesis geo : aer_selection_tube k S Xi D curved V P.


(** Source for [aer_inward_open_carrier]: blueprint eq:in:bulksigned.
    Restriction to an open set preserves the support of the
    weight at every point of that open set. *)
Theorem aer_inward_open_carrier x :
  carrier0 x <-> carrier x /\ W (p x).
Proof.
have [_ [_ [_ [_ [_ [integral _]]]]]] := geo.
have near := @aer_open_support R n m U O V oo integral.1 x.
split.
- move=> [ox sx]; exact (conj (conj ox.1 ((near ox).1 sx)) ox.2).
move=> [[ux sx] wx]; have ox : O x := conj ux wx.
exact (conj ox ((near ox).2 sx)).
Qed.

(** Source for [aer_inward_open_height]: blueprint eq:sx:signed:physical
    and eq:in:bulksigned. In the new instance of Theorem 3.1 the
    height is measured only over the open patch. *)
Lemma aer_inward_open_height (b : R) :
  (forall x, carrier x -> W (p x) -> N (x-p x) <= b) ->
  forall x, carrier0 x -> N (x-q x) <= b.
Proof.
move=> high x cx.
have [sx wx] := (aer_inward_open_carrier x).1 cx.
by rewrite (nearest cx.1).2; exact (high _ sx wx).
Qed.

(** Source for [aer_inward_open_proper]: blueprint st:setting.
    The whole support over a compact subset of the new base
    is retained by the restriction. *)
Lemma aer_inward_open_proper :
  @aer_proper_on_support R n m O V0 q base.
Proof.
have [_ [_ [_ [_ [_ [_ [_ [proper _]]]]]]]] := geo.
move=> C cc cs.
have full := proper C cc (fun y cy => (cs y cy).1).
have same : carrier0 `&` (q @^-1` C) = carrier `&` (p @^-1` C).
  apply/seteqP; split=> x [cx ax].
  - split; first exact ((aer_inward_open_carrier x).1 cx).1.
    by move: ax; rewrite /preimage /= (nearest cx.1).2.
  have local0 := (aer_inward_open_carrier x).2 (conj cx (cs _ ax).2).
  by split=> //; rewrite /preimage /= (nearest local0.1).2.
by rewrite same.
Qed.

(** Source for [aer_inward_open_selection]: blueprint eq:in:bulksigned
    and st:setting. Allard's open restriction preserves integrality
    and stationarity. The inherited fields supply the same bounds
    for the reference tensor and its derivative. *)
Theorem aer_inward_open_selection :
  aer_selection_tube k base Xi D curved V0 P.
Proof.
have [smooth [tensor [derivative [flat [bound [integral [zero [_ diff]]]]]]]] := geo.
have [i z] := @aer_open_integral_stationary R n m U O V (@subIsetl X U _) oo integral zero.
split; first exact (aer_open_submanifold smooth ow).
split; first exact (@aer_inward_open_tensor R n m S U W k tube ow Xi tensor).
split; first exact (@aer_inward_open_curvature R n m S U W k tube ow Xi D derivative).
split; first by move=> flag y by0; exact (flat flag _ by0.1).
split; first exact (@aer_inward_open_tensor_bound R n S W k ow Xi bound).
split=> //; split=> //; split; first exact aer_inward_open_proper.
exact (@aer_inward_open_differential R n m S U W k tube ow P diff).
Qed.

(** Source for [aer_inward_open_projected]: blueprint eq:st:measures.
    On every subset of the patch the new projected mass
    is the original projected mass. *)
Theorem aer_inward_open_projected (A : set X) :
  A `<=` W -> nu0 A = nu A.
Proof.
move=> aw.
have [_ [_ [_ [_ [_ [integral _]]]]]] := geo.
rewrite /measure_pushforward allard_local_open_restrict_weight.
rewrite (aer_weight_on_support integral.1 ((q @^-1` A) `&` O))
  (aer_weight_on_support integral.1 (p @^-1` A)).
congr mu; apply/seteqP; split=> x.
- move=> [cx [hit ox]]; split=> //.
  by move: hit; rewrite /preimage /= (nearest ox).2.
move=> [cx hit]; have ox : O x := conj cx.1 (aw _ hit).
by split=> //; split=> //; rewrite /preimage /= (nearest ox).2.
Qed.

(** Source for [aer_inward_open_embed]: blueprint eq:st:measures.
    The map on the local Grassmann bundles is the inclusion. *)
Definition aer_inward_open_embed (z : L0) : L :=
  exist _ (set_val z) (mem_set (set_valP z).1).

Local Notation i := aer_inward_open_embed.

(** Source for [aer_inward_open_embed_value]: blueprint eq:in:bulksigned.
    The foot point, the tilt and the reference density are
    unchanged on each element of the smaller bundle. *)
Theorem aer_inward_open_embed_value (z : L0) :
  [ /\ q (pos0 z) = p (pos (i z)),
    aer_tube_tilt B0 z = aer_tube_tilt tube (i z) &
    @aer_tube_weight R n m base O Xi D curved z =
      @aer_tube_weight R n m S U Xi D curved (i z) ].
Proof.
have ox : O (pos0 z) := set_valP z.
have same := (nearest ox).2.
have by0 : base (p (pos0 z)) := conj (aer_tube_range tube ox.1) ox.2.
have proj := @aer_inward_open_projector R n m S U W k tube ow _ by0.
split; first exact same.
- by rewrite /aer_tube_tilt /aer_tilt !aer_tangent_planeE same proj.
by rewrite /aer_tube_weight /aer_reference_weight /aer_normal_derivative same proj.
Qed.

(** Source for [aer_inward_open_embed_measure]: blueprint eq:st:measures.
    In the old bundle the restricted varifold is ordinary
    restriction to the inverse image of the new domain. *)
Theorem aer_inward_open_embed_measure :
  measure_pushforward i V0 = measure_restrict V (pos @^-1` O).
Proof.
apply: funext=> A.
rewrite /measure_pushforward /measure_restrict /allard_local_open_restrict
  /allard_local_to_ambient /measure_pushforward.
congr V; apply/seteqP; split=> z.
- move=> [w aw eqn].
  have eqz : i w = z by apply: val_inj; exact eqn.
  by rewrite -eqz; split=> //; exact: (set_valP w).
move=> [oz az].
pose w := (exist _ (set_val z) (mem_set oz) : L0).
have eqn : i w = z by apply: val_inj.
by exists w=> //; rewrite /preimage /= eqn.
Qed.
End InwardOpenVarifold.
