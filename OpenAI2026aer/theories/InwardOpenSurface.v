(** OpenAI (2026), Lemma 8.1. Restriction of the reference surface and its nearest projection. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom TangentConeUP TangentConeLocal HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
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
From Allard Require Import AllardFiniteTangentProjector.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardOpenSurface.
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


(** Source for [aer_inward_open_tangent]: blueprint eq:in:bulksigned
    and st:setting. Passing to a relatively open patch leaves
    the tangent cone unchanged. *)
Lemma aer_inward_open_tangent y :
  W y -> Tan base y = Tan S y.
Proof.
move=> wy; apply: norm_tangent_open_restriction.
exact ((norm_domain_interior_neighbourhood GN W y).2 (open_nbhs_nbhs (conj ow wy))).
Qed.

(** Source for [aer_inward_open_projector]: blueprint st:manifold.
    Both orthogonal projectors represent the same tangent plane. *)
Lemma aer_inward_open_projector y :
  base y -> tau base y = tau S y.
Proof.
move=> by0.
have [_ [F [eqn pr]]] := @allard_finite_tangent_projector_specification R n m
  S 2%N y isT surface by0.1.
apply: (@allard_finite_tangent_projector_unique R n m base y _ _
  (@allard_finite_tangent_projector_specification R n m base 2%N y isT
    (aer_open_submanifold surface ow) by0)).
split=> //; exists F; split=> //.
by rewrite (aer_inward_open_tangent by0.2).
Qed.

(** Source for [aer_inward_open_form]: blueprint st:manifold.
    Test the normal-field identity on the smaller surface.
    Each normal field on the larger one is available there. *)
Lemma aer_inward_open_form y b :
  W y -> @is_local_second_fundamental_form R n base y b ->
    @is_local_second_fundamental_form R n S y b.
Proof.
move=> wy; rewrite /is_local_second_fundamental_form (aer_inward_open_tangent wy).
move=> [symm add perp identity]; split=> //.
move=> A g L v w normal0 diff tx ty.
apply: (identity A g L v w _ diff tx ty)=> x u bx ax.
by rewrite (aer_inward_open_tangent bx.2); exact (normal0 x u bx.1 ax).
Qed.

(** Source for [aer_inward_open_nearest]: blueprint st:setting
    and eq:in:bulksigned. Keep the whole fibre over the patch.
    A nearest competitor for the smaller closed set is also a
    nearest competitor for the larger one. *)
Theorem aer_inward_open_nearest x :
  O x -> federer1959_unp (closure base) x /\ q x = p x.
Proof.
move=> [ux wx].
have [near uniq] := federer1959_nearest_point_specification (aer_tube_unique tube ux).
have member : closure base (p x) := subset_closure (conj (aer_tube_range tube ux) wx).
have sub := @closureS X base S (@subIsetl X S W).
have first : is_inner_nearest hB x (closure base) (p x).
  constructor=> // y cy; exact (inner_nearest_minimal_law near (sub y cy)).
have one : federer1959_unique_nearest (closure base) x (p x).
  split=> // y cy; apply: (uniq y); constructor.
  - exact (sub _ (inner_nearest_member_law cy)).
  move=> z cz; exact (le_trans (inner_nearest_minimal_law cy member)
    (inner_nearest_minimal_law near cz)).
have unp : federer1959_unp (closure base) x by exists (p x).
split=> //; exact (one.2 _ (federer1959_nearest_point_specification unp).1).
Qed.

(** Source for [aer_inward_open_domain]: blueprint st:setting.
    The ambient domain is open by continuity of nearest projection
    on the old tube. *)
Lemma aer_inward_open_domain : open O.
Proof.
have [D0 smooth] := (@norm_class_firstP R E E N N GN GN U p).1 (aer_nearest_class_one tube).1.
rewrite openE=> x [ux wx].
have nu := open_nbhs_nbhs (conj (aer_tube_open tube) ux).
have nw := open_nbhs_nbhs (conj ow wx).
exact (filterI nu (@aer_class_one_continuous_at R n U p D0 smooth x ux W nw)).
Qed.

(** Source for [aer_inward_open_tube]: blueprint eq:in:bulksigned
    and st:setting. Use the same curvature constant on the
    restricted surface and the same height on each fibre. *)
Theorem aer_inward_open_tube : @aer_nearest_tube R n m base O k.
Proof.
constructor.
- exact (aer_open_submanifold surface ow).
- exact (aer_tube_curvature tube).
- move=> y by0 b form; rewrite (aer_inward_open_tangent by0.2).
  exact (aer_tube_form tube by0.1 (aer_inward_open_form by0.2 form)).
- exact aer_inward_open_domain.
- move=> x ox; exact (aer_inward_open_nearest ox).1.
- move=> x ox; rewrite (aer_inward_open_nearest ox).2.
  exact (conj (aer_tube_range tube ox.1) ox.2).
move=> x ox; rewrite (aer_inward_open_nearest ox).2; exact (aer_tube_thin tube ox.1).
Qed.

(** Source for [aer_inward_open_differential]: blueprint eq:in:bulksigned.
    The original differential is still the differential of
    projection on the open part. *)
Theorem aer_inward_open_differential (D : E -> H) :
  is_norm_class_one_field N N U p D -> is_norm_class_one_field N N O q D.
Proof.
move=> smooth.
have inside x (ox : O x) := (norm_domain_interior_neighbourhood GN O x).2
  (open_nbhs_nbhs (conj aer_inward_open_domain ox)).
have local0 := norm_class_one_field_open_restriction (@subIsetl X U _) inside smooth.
constructor.
- exact (norm_class_continuous (aer_nearest_class_one aer_inward_open_tube).1).
- move=> x ox; exact (@norm_differential_domain_agreement R E E N N GN O p q x
    (D x) (fun y oy => esym (aer_inward_open_nearest oy).2)
    (norm_class_one_differential local0 ox)).
exact (norm_class_one_continuity local0).
Qed.

Variables (Xi : E -> J) (D : E -> H).

(** Source for [aer_inward_open_tensor]: blueprint eq:st:Xi.
    The two tensor fields are left unchanged on the ambient space. *)
Theorem aer_inward_open_tensor :
  @aer_reference_tensor R n m S Xi -> @aer_reference_tensor R n m base Xi.
Proof.
move=> tensor y by0 b form v w.
rewrite (aer_inward_open_projector by0).
exact (tensor y by0.1 b (aer_inward_open_form by0.2 form) v w).
Qed.

(** Source for [aer_inward_open_curvature]: blueprint st:curved.
    Restrict the domain of each extension to W before using
    the derivative of the mean curvature field. *)
Theorem aer_inward_open_curvature :
  @aer_tangential_derivative R n m S (aer_mean_field Xi) D ->
  @aer_tangential_derivative R n m base (aer_mean_field Xi) D.
Proof.
move=> derivative A g y L by0 agree diff.
rewrite (aer_inward_open_projector by0).
have wy := (norm_domain_interior_neighbourhood GN W y).2 (open_nbhs_nbhs (conj ow by0.2)).
have inside := norm_domain_intersection_interior (norm_differential_interior diff) wy.
apply: (derivative (A `&` W) g y L by0.1 _ (norm_differential_restrict (@subIsetl X A W) inside diff)).
by move=> x sx [ax wx]; exact (agree x (conj sx wx) ax).
Qed.

(** Source for [aer_inward_open_tensor_bound]: blueprint st:curved.
    The bound on the derivative of the second fundamental form
    is inherited in the same manner. *)
Theorem aer_inward_open_tensor_bound :
  @aer_tensor_derivative_bound R n S k Xi ->
  @aer_tensor_derivative_bound R n base k Xi.
Proof.
move=> bound A g y L by0 agree diff v tv.
rewrite (aer_inward_open_tangent by0.2) in tv.
have wy := (norm_domain_interior_neighbourhood GN W y).2 (open_nbhs_nbhs (conj ow by0.2)).
have inside := norm_domain_intersection_interior (norm_differential_interior diff) wy.
apply: (bound (A `&` W) g y L by0.1 _ (norm_differential_restrict (@subIsetl X A W) inside diff) v tv).
by move=> x sx [ax wx]; exact (agree x (conj sx wx) ax).
Qed.
End InwardOpenSurface.
