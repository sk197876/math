(** OpenAI (2026), Lemma 8.1. The local scalar estimate in the physical chart. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardScalarCells.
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
Variables (k A0 L0 : R).
Local Notation M := ((2:R)^+m).
Local Notation K := (M*(1+M*k^+2)).
Local Notation cc := (@aer_scalar_curvature R m k).
Local Notation factor := (aer_scalar_column_factor A0 L0).
Local Notation coef := ((3+cc)*((m%:R+1)*factor)).
Local Notation outer := [set x : Y | NT x < 4].
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation R0 s := ((s^+m)^-1).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Local Notation ball := [set x : Y | NT x < 1].
Local Notation shape := (@aer_chart_maps R n m).
Variables (S U : set X) (tube : @aer_nearest_tube R n m S U k)
  (Xi : E -> J) (D : E -> H) (curved : bool)
  (V : set (bundle U) -> \bar R) (P : E -> H).
Local Notation p := (point S).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation nu := (measure_pushforward p weight).
Local Notation count := (@aer_density_count R n m U V p P).
Local Notation F := (fun z : bundle U => p (pt (set_val z))).
Local Notation proj f := (measure_pushforward F (measure_with_density V (real_total_integrand f))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation ref := (@aer_tube_weight R n m S U Xi D curved).
Local Notation tau := (fun Z => (proj tilt Z + proj ref Z)%E).
Variables (W : set X) (A Q : set Y) (phi : E -> T) (psi : T -> E)
  (M0 : T -> Hom T E) (C0 : E -> Hom E T).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r (psi @` Q))).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation patch y r := (psi @` (ob y r)).
Local Notation ch y r := (aer_dilation_chart y r A M0 W phi psi C0).
Hypotheses (geo : aer_selection_tube k S Xi D curved V P)
  (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cq : compact Q) (qa : Q `<=` A)
  (cm : norm_class GT GO A M0 1%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (C0 y))
  (dm : forall z, A z -> has_norm_differential NT N A psi z (M0 z)).
Variables (L t0 r l : R).
Hypotheses (ow : open W) (large : 5* l <= r) (rl : r <= L0)
  (bounds : aer_base_metric_bounds A M0 Q r A0 L0)
  (law : aer_patch_count_law n m k A0 L0 L t0)
  (ap : 0 < A0) (lp : 0 < l).
Local Notation s := (5* l).
Local Notation low := (A0^-1*euclidean_unit_ball_volume R m).
Local Notation wide y := (patch y (4*s)).
Local Notation level := (fun (y : Y) (a : R) =>
  aer_selection_chart A0 L0 S (patch y a) (patch y (4*a)) a (ch y a)).
Local Notation picked y e q := (aer_selected_patch k A0 S V P (ch y s) s e L q).
Local Notation wrong q := [set x | count x <> ((q%:R)%:E)].
Local Notation bad y q := (patch y (4* l) `&` wrong q).
Local Notation bound e := ((5:R)^+m*(A0*(2*(L*e)))).
Local Notation cost q := (K+A0*((8+4*q%:R)*L)).


(** Source for [aer_inward_cell_charts]: blueprint eq:in:localscalar.
    Allow an extra mesh beyond the fourfold closed ball so
    that the signed estimate and the scalar estimate use the
    same cell. The largest working radius is five meshes. *)
Lemma aer_inward_cell_charts (y : Y) :
  cb y (4*s) `<=` Q -> level y l /\ level y s.
Proof.
move=> room.
have sp := mulr_gt0 (ltr0n R 5) lp.
have lr := le_trans (ler_peMl (ltW lp) (ltac:(by rewrite ler1n) : (1:R) <= 5)) large.
have inc : cb y (4* l) `<=` Q.
  move=> x close; apply: room.
  by apply: (le_trans close); move: lp; lra.
split.
- exact (aer_dilation_selection_chart lp chart cm dc dm ow qa bounds lr rl inc).
exact (aer_dilation_selection_chart sp chart cm dc dm ow qa bounds large rl room).
Qed.

(** Source for [aer_inward_cell_defect]: blueprint eq:in:localdensity.
    A defect normalised with the mesh is also an upper bound
    with the larger working radius. *)
Lemma aer_inward_cell_defect (y : Y) (e : R) :
  0 <= e -> (tau (wide y) <= (e* l^+m)%:E)%E ->
  ((R0 s)%:E * tau (wide y) <= e%:E)%E.
Proof.
move=> en small.
have sp := mulr_gt0 (ltr0n R 5) lp.
have pos := exprn_gt0 m sp.
have nn : (0 <= (R0 s)%:E)%E by rewrite lee_fin invr_ge0 ltW.
have ls : l <= s by move: lp; lra.
have step := ler_wpM2l en (lerXn2r m (ltW lp) (ltW sp) ls).
apply: (le_trans (lee_wpmul2l nn small)).
rewrite -EFinM lee_fin mulrC ler_pdivrMr //.
Qed.

(** Source for [aer_inward_cell_selection]: blueprint eq:in:localscalar.
    Apply Lemma 2.5 on the enlarged chart. Use the resulting
    error for the exceptional volume, before identification
    of the selected count. *)
Theorem aer_inward_cell_selection (y : Y) (e : R) :
  cb y (4*s) `<=` Q -> 0 <= e <= t0 ->
  (tau (wide y) <= (e* l^+m)%:E)%E ->
  ((low* l^+m)%:E <= Ha (patch y l))%E /\
  exists q : nat, picked y e q /\ (Ha (bad y q) <= (bound e* l^+m)%:E)%E.
Proof.
move=> room /andP[en et] small.
have [first second] := aer_inward_cell_charts room.
split; first exact (andP (aer_patch_volume_bounds first ap)).1.
have defect := aer_inward_cell_defect en small.
have [q chosen] := @law S U tube Xi D curved V P _ _ s e _ geo second en et defect.
exists q; split=> //.
have sub : bad y q `<=` (patch y s `&` wrong q).
  move=> u [[x hx <-] bad0]; split=> //.
  exists x=> //; apply: (lt_trans hx); move: lp; lra.
have hi := aer_patch_inner_error second chosen.
apply: (le_trans (measure_mono (@hausdorff_measure_is_measure R X m) sub)).
apply: (le_trans hi).
by rewrite lee_fin exprMn mulrAC.
Qed.

(** Source for [aer_inward_cell_variation]: blueprint eq:in:localscalar.
    Return to the unscaled coordinate variation. Apply Lemma 2.5
    with the actual enlarged energy, so the resulting bound can
    be summed with nonconstant weights. *)
Theorem aer_inward_cell_variation (y : Y) (e : R) (q : nat) (rho : set Y -> \bar R) :
  cb y (4*s) `<=` Q -> 0 <= e <= t0 ->
  (tau (wide y) <= (e* l^+m)%:E)%E ->
  picked y e q -> aer_chart_variation S V Q phi psi q rho ->
  (rho (ob y s) <= (cost q)%:E * tau (wide y))%E.
Proof.
move=> room /andP[en et] small picked0 [mn [rn [mm [rm var]]]].
have sp := mulr_gt0 (ltr0n R 5) lp.
have sys := (aer_inward_cell_charts room).2.
have bound0 := aer_patch_defect chart qa var geo law sp room sys.
apply: (bound0 tube).
- by apply: (le_trans (aer_inward_cell_defect en small)); rewrite lee_fin.
by exists e,L.
Qed.

(** Source for [aer_inward_cell_closed]: blueprint eq:sx:signed:small.
    The closed ball used to measure the mass defect in the
    signed estimate lies in the preceding open ball. *)
Lemma aer_inward_cell_closed (y : Y) (rho : set Y -> \bar R) :
  is_measure rho -> (rho (cb y (4* l)) <= rho (ob y s))%E.
Proof.
move=> mr; apply: (measure_mono mr)=> x hx.
by apply: (le_lt_trans hx); move: lp; lra.
Qed.
End InwardScalarCells.
