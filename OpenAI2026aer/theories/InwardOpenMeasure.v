(** OpenAI (2026), Lemma 8.1. Localisation of projected mass and weighted charges. *)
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
From OpenAI2026aer Require Import InwardOpenVarifold InwardOpenImage
  MassExcess ChartVariation ProjectedComparison.
From Allard Require Import AllardFiniteTangentProjector AllardLocalLimitStationary
  AllardLocalIntegralDensity.
From Federer Require Import TangentConeUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardOpenMeasure.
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
Local Notation rule := (@aer_inward_open_projected R n m S U W k tube V Xi D curved P geo).
Local Notation geo0 := (@aer_inward_open_selection R n m S U W k tube ow V Xi D curved P geo).
Local Notation i := (@aer_inward_open_embed R n m S U W).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation F := (fun z : L => p (pos z)).
Local Notation F0 := (fun z : L0 => q (pos0 z)).
Local Notation proj w := (measure_pushforward F (measure_with_density V (real_total_integrand w))).
Local Notation proj0 w := (measure_pushforward F0 (measure_with_density V0 (real_total_integrand w))).


(** Source for [aer_inward_open_measure]: blueprint eq:st:measures
    and eq:in:bulksigned. The projected measure of the restricted
    tube is the restriction of the projected measure. *)
Theorem aer_inward_open_measure : nu0 = measure_restrict nu W.
Proof.
apply: funext=> A.
rewrite /measure_restrict -(rule (@subIsetl X W A)).
rewrite /measure_pushforward !allard_local_open_restrict_weight.
congr mu; apply/seteqP; split=> x.
- move=> [ax ox]; split=> //.
  have hit : W (q x) by rewrite (nearest ox).2; exact ox.2.
  exact (conj hit ax).
by move=> [[_ ax] ox].
Qed.

(** Source for [aer_inward_open_variation]: blueprint eq:st:variation.
    Both coordinate measures are unchanged on a compact chart
    patch inside the new base. The same variation measure
    therefore represents the two signed actions. *)
Theorem aer_inward_open_variation (K : set Y) (phi : E -> T) (psi : T -> E)
    (Q : nat) (sigma : set Y -> \bar R) :
  psi @` K `<=` W ->
  aer_chart_variation S V K phi psi Q sigma ->
  aer_chart_variation base V0 K phi psi Q sigma.
Proof.
move=> sub.
have eqn : measure_restrict nu0 (psi @` K) = measure_restrict nu (psi @` K).
  apply: funext=> A; rewrite /measure_restrict.
  exact (rule (subset_trans (@subIsetl X (psi @` K) A) sub)).
by rewrite /aer_chart_variation eqn.
Qed.

(** Source for [aer_inward_open_mass]: blueprint eq:st:ML.
    The reference integral is a subset integral in both
    expressions. Extend by zero off the new base. *)
Theorem aer_inward_open_mass (f : X -> R) (Q a : R) :
  (forall x, ~ base x -> f x = 0) ->
  aer_mass_excess S nu Ha Q f a -> aer_mass_excess base nu0 Ha Q f a.
Proof.
move=> off [b [c [first second eqn]]].
have [_ [_ [_ [_ [_ [integral [_ [_ smooth]]]]]]]] := geo.
have mn := measure_pushforward_is_measure p (local_varifold_weight_is_measure integral.1).
have mw := aer_projected_base_measurable integral smooth (open_borel_set ow).
exists b,c; split=> //.
- rewrite aer_inward_open_measure.
  apply: (@restricted_integral_zero_extension_iff R X nu mn W _ _ mw).2.
  have offw x (out : ~ W x) : f x = 0 := off x (fun hit => out hit.2).
  exact ((@real_subset_integral_total R X nu W f f _ (fun _ _ => erefl) offw).2 first).
apply: (@real_subset_integral_total R X Ha base f f _ (fun _ _ => erefl) off).2.
have offs x (out : ~ S x) : f x = 0 := off x (fun hit => out hit.1).
exact ((@real_subset_integral_total R X Ha S f f _ (fun _ _ => erefl) offs).1 second).
Qed.

Variables (K : set X) (w : L -> line) (v : L0 -> line).
Hypotheses (ck : compact K) (kb : K `<=` base)
  (wn : forall z, 0 <= w z) (cw : continuous w)
  (vn : forall z, 0 <= v z) (cv : continuous v)
  (value : forall z, v z = w (i z)).

(** Source for [aer_inward_open_charge]: blueprint eq:sx:signed:small
    and eq:in:bulksigned. Use the same compact set above the patch
    for the mass of a Borel subset and the integral of a test. *)
Theorem aer_inward_open_charge :
  (forall A, borel_set A -> A `<=` K -> proj0 v A = proj w A) /\
  (forall (f : X -> line) (a : R), is_borel_function f ->
    (forall x, `|f x| <= 1) -> (forall x, ~ K x -> f x = 0) ->
    int (proj w) f a -> int (proj0 v) f a).
Proof.
have [_ [_ [_ [_ [_ [integral [_ [proper smooth]]]]]]]] := geo.
have [_ [_ [_ [_ [_ [integral0 [_ [_ smooth0]]]]]]]] := geo0.
pose C := (carrier `&` (p @^-1` K))%classic.
have cu : C `<=` U by move=> x [[ux _] _].
have pre := @allard_local_compact_preimage R n m U C
  (proper K ck (fun y ky => (@kb _ ky).1)) cu.
have cf : continuous F := aer_projected_continuous smooth.
have cf0 : continuous F0 := aer_projected_continuous smooth0.
have mo : measure_measurable V (pos @^-1` O).
  apply: (radon_open_measurable integral.1.2).
  have oo0 : open O := oo.
  by apply: open_comp=> // z _; exact (@aer_position_continuous R n m U z).
have image := @aer_inward_open_embed_measure R n m S U W V.
have point z : F0 z = F (i z) := (nearest (set_valP z)).2.
have stay z (hit : K (F z)) : O (pos z) := conj (set_valP z) (@kb _ hit).2.
have keep z (sz : measure_support V z) (hit : K (F z)) : C (pos z).
  exact (conj (@aer_bundle_support R n m U V integral.1 z sz) hit).
split.
- move=> A ba sub.
  exact (@aer_inward_open_image_mass R L L0 X V V0 integral.1.1 integral.1.2
    integral0.1.1 integral0.1.2 F F0 w v (pos @^-1` O) (pos @^-1` C)
    cf cf0 wn cw vn cv mo pre i image point value A ba
    (fun z hit => stay z (sub _ hit)) (fun z sz hit => keep z sz (sub _ hit))).
move=> f a bf bound off test.
apply: (@aer_inward_open_image_test R L L0 X V V0 integral.1.1 integral.1.2
  integral0.1.1 integral0.1.2 F F0 w v (pos @^-1` O) (pos @^-1` C)
  cf cf0 wn cw vn cv mo pre i image point value f 1 a bf ler01 bound _ _ test).
- by move=> z out; apply: off=> hit; exact (out (stay _ hit)).
move=> z sz nz; apply: (keep z sz); apply: contrapT=> out.
by rewrite (off _ out) eqxx in nz.
Qed.
End InwardOpenMeasure.
