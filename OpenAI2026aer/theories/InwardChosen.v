(** OpenAI (2026), Lemma 8.1. Identification of the common count. *)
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

From OpenAI2026aer Require Import PatchVariation ChartVariation InwardInteger InwardScalarCells.
From mathcomp Require Import finmap cardinality.

From OpenAI2026aer Require Import BaseDistance InwardChartRadius InwardContinuous
  InwardCutoffProfile InwardWeightEstimate InwardCollarDepth
  ChartPullback InwardMesh InwardCover InwardCellWeights InwardDual InwardChartFamily
  InwardFamilyMass InwardAverage InwardSelection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardChosen.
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
Variables (L t0 r h H0 : R).
Local Notation t := (aer_inward_interior r h).
Local Notation l := (aer_inward_mesh r h H0).
Hypotheses (ow : open W) (rl : r <= L0)
  (bounds : aer_base_metric_bounds A M0 Q r A0 L0)
  (law : aer_patch_count_law n m k A0 L0 L t0)
  (ap : 0 < A0) (ln : 0 <= L).
Variables (e : R) (j : nat) (z : 'I_j -> Y).
Hypotheses (rp : 0 < r) (hp : 0 < h) (tiny : 8*h <= 1)
  (large : 1 <= H0) (room : 20 <= H0) (cover : aer_inward_cover r t l H0 z).
Local Notation mesh := (@aer_inward_mesh_size R r h H0 rp hp tiny large).
Local Notation u0 := (5* l).
Local Notation low := (A0^-1*euclidean_unit_ball_volume R m).
Local Notation wide y := (patch y (4*u0)).
Local Notation picked y q := (aer_selected_patch k A0 S V P (ch y u0) u0 e L q).
Local Notation bound := ((5:R)^+m*(A0*(2*(L*e)))).
Local Notation cost q := (K+A0*((8+4*q%:R)*L)).
Local Notation loss := (@aer_inward_scalar_constant R m k A0 L).
Local Notation tv q sigma := (aer_chart_variation S V Q phi psi q sigma).
Hypotheses (small : 0 <= e <= t0) (gap : 2*bound < low)
  (energy : forall i, (tau (wide (z i)) <= (e* l^+m)%:E)%E).
Variables (s rho : X -> R) (u : X -> X).
Hypotheses (dist : @aer_base_distance R n U m S W s rho u)
  (normal : @aer_inward_normal R m n A psi rho)
  (far : forall y, S y -> ~ W y -> r^+2 <= s y)
  (in0 : forall x, NT x < r -> Q x).
Local Notation space0 := (@aer_inward_family_room R m n r h H0 j z
  rp hp tiny large cover S W A Q phi psi chart U s rho u dist normal in0 qa room).
Variables (d : nat) (M1 : R) (f df : R -> R).
Hypotheses (dp : (0 < d)%N) (profile : aer_inward_profile f df M1).
Local Notation test := (@aer_inward_continuous R X S s r).
Local Notation int mu g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation area g a := (is_measure_subset_integral Ha S (real_total_integrand g) a%:E).
Variables (q0 : nat) (a F0 b : R) (g : X -> R).
Hypotheses (an : 0 <= a) (one : a*r^+m = 1) (fn0 : 0 <= F0)
  (cg : test g) (active : forall y, S y -> g y <> 0 -> s y <= (r/2)^+2)
  (cap : forall y, S y -> `|g y| <= F0*a)
  (ig : int nu g b) (rg : area g 1) (close : `|b-q0%:R| <= 1/4)
  (absorb : F0*loss*8^+m*e*(1+q0%:R) <= 1/4).

(** Source for [aer_inward_chosen]: blueprint eq:in:localscalar.
    The fixed average identifies the common count with the
    density at the original centre. Keep the actual charge
    of the enlarged cells in the variation estimate. *)
Theorem aer_inward_chosen :
  (forall i, picked (z i) q0) /\
  exists sigma, tv q0 sigma /\ forall i,
    (sigma (ob (z i) u0) <= (cost q0)%:E*tau (wide (z i)))%E.
Proof.
have [/andP[lp _] /andP[low0 _] _ _] := mesh.
have tn := le_trans (divr_ge0 (ltW rp) (ler0n R 2)) low0.
have inside i := (space0.2 i).1.
have [q [sigma [selected var charge]]] :=
  @aer_inward_family_normalised R n m k A0 L0 S U tube Xi D curved V P
    W A Q phi psi M0 C0 geo chart cq qa cm dc dm L t0 r l ow space0.1 rl
    bounds law ap lp t e j z tn (aer_inward_cover_range cover)
    (aer_inward_cover_hits cover) inside small ln gap energy.
have [na [nr [ma [mr vt]]]] := var.
have [_ [_ [_ [_ [_ [integral [_ [proper smooth]]]]]]]] := geo.
have [mn [mm [bn [bm [fn [fm ae]]]]]] :=
  @aer_inward_patch_measures R m n S W A phi psi chart C0 M0 cm dc dm
    U k tube V Q P cq qa integral proper smooth.
have [nn _] := @aer_inward_scalar_cost R m k A0 L ap ln q.
have en := (andP small).1.
have high := @aer_inward_family_average R m n r h H0 d M1 j z f df
  rp hp tiny large profile cover S W A Q phi psi chart U s rho u dist normal far in0 qa
  dp room nu Ha cq mn mm bn bm fn fm ae na nr ma mr q%:R sigma vt
  a F0 loss e b g an one fn0 nn en (ler0n R q) cg active cap charge ig rg.
have pos := mulr_ge0 (mulr_ge0 (mulr_ge0 fn0 nn) (exprn_ge0 m (ler0n R 8))) en.
have eqn := aer_inward_selected_integer pos absorb high close.
rewrite -eqn; split=> //; exists sigma; split=> // i.
exact (@aer_inward_cell_variation R n m k A0 L0 S U tube Xi D curved V P
  W A Q phi psi M0 C0 geo chart qa cm dc dm L t0 r l ow space0.1 rl bounds law lp
  _ _ _ _ (inside i) small (energy i) (selected i) var).
Qed.
End InwardChosen.
