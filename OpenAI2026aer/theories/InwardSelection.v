(** OpenAI (2026), Lemma 8.1. The common integer on the covering cells. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardSelection.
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
Variables (t e : R) (j : nat) (z : 'I_j -> Y).
Hypotheses (tn : 0 <= t) (inside : forall i, NT (z i) <= t)
  (cover : forall x : Y, NT x <= t -> exists i, mdist (z i) x <= l/2)
  (room : forall i, cb (z i) (4*s) `<=` Q)
  (small : 0 <= e <= t0) (ln : 0 <= L)
  (gap : 2*bound e < low)
  (energy : forall i, (tau (wide (z i)) <= (e* l^+m)%:E)%E).
Local Notation area := (psi @` Q).
Local Notation tv q rho := (aer_chart_variation S V Q phi psi q rho).
Local Notation select := (@aer_inward_cell_selection R n m k A0 L0 S U tube Xi D
  curved V P W A Q phi psi M0 C0 geo chart qa cm dc dm L t0 r l ow large rl bounds law ap lp).
Local Notation vary := (@aer_inward_cell_variation R n m k A0 L0 S U tube Xi D
  curved V P W A Q phi psi M0 C0 geo chart qa cm dc dm L t0 r l ow large rl bounds law lp).


(** Source for [aer_inward_scalar_constant]: blueprint eq:in:localscalar.
    Separate the linear dependence on the selected count. *)
Definition aer_inward_scalar_constant := K+A0*(8*L).

Local Notation loss := aer_inward_scalar_constant.

(** Source for [aer_inward_scalar_cost]: blueprint eq:in:localscalar. *)
Lemma aer_inward_scalar_cost (q : nat) :
  0 <= loss /\ 0 <= cost q <= loss*(1+q%:R).
Proof.
have nn := exprn_ge0 m (ler0n R 2).
have pos := mulr_ge0 nn (addr_ge0 ler01 (mulr_ge0 nn (sqr_ge0 k))).
have extra := mulr_ge0 (ltW ap) (mulr_ge0 (ler0n R 8) ln).
have qn := ler0n R q.
have hi : 8+4*(q%:R:R) <= 8*(1+q%:R) by lra.
have step := ler_wpM2l (ltW ap) (ler_wpM2r ln hi).
have eqn : A0*(8*(1+q%:R)*L) = A0*(8*L)*(1+q%:R) by ring.
rewrite eqn in step.
split; first exact (addr_ge0 pos extra).
apply/andP; split.
- exact (addr_ge0 pos (mulr_ge0 (ltW ap)
    (mulr_ge0 (addr_ge0 (ler0n R 8) (mulr_ge0 (ler0n R 4) qn)) ln))).
rewrite /aer_inward_scalar_constant [(K+A0*(8*L))*_]mulrDl.
apply: (lerD _ step).
by rewrite [K*(1+_)]mulrDr mulr1 lerDl mulr_ge0.
Qed.

(** Source for [aer_inward_family_count]: blueprint eq:in:localscalar.
    The two exceptional sets cannot fill a common ball of
    radius one mesh. Compare the selected counts first in
    the overlaps and then along the radial chains. *)
Theorem aer_inward_family_count : exists q, forall i, picked (z i) e q.
Proof.
have [a all] := choice (fun i => (select (@room i) small (energy i)).2).
have volume i := (select (@room i) small (energy i)).1.
have [q same] := @aer_inward_equal_counts R m t l j z tn lp inside cover
  n psi count a (bound e) low gap volume (fun i => (all i).2).
by exists q=> i; rewrite -(same i); exact (all i).1.
Qed.

(** Source for [aer_inward_family_variation]: blueprint eq:in:localscalar.
    Bound the variation in the original coordinates by the
    actual charge of each enlarged cell. *)
Theorem aer_inward_family_variation (q : nat) (rho : set Y -> \bar R) :
  (forall i, picked (z i) e q) -> tv q rho ->
  forall i, (rho (ob (z i) s) <= (cost q)%:E*tau (wide (z i)))%E.
Proof.
move=> all var i.
exact (vary (@room i) small (energy i) (all i) var).
Qed.

(** Source for [aer_inward_family_normalised]: blueprint eq:in:localscalar.
    For the fixed comparison test use the uniform upper
    bound on the charge and the linear cost in the count. *)
Theorem aer_inward_family_normalised :
  exists (q : nat) (rho : set Y -> \bar R),
    [ /\ (forall i, picked (z i) e q), tv q rho &
      forall i, (rho (ob (z i) s) <= (loss*(1+q%:R)*(e* l^+m))%:E)%E ].
Proof.
have [q all] := aer_inward_family_count.
have [rho var] := aer_chart_variation_exists q geo chart cq qa cm dc dm.
exists q,rho; split=> // i.
have [_ /andP[nn cap]] := aer_inward_scalar_cost q.
apply: (le_trans (aer_inward_family_variation all var i)).
have pos : (0 <= (cost q)%:E)%E by rewrite lee_fin.
apply: (le_trans (lee_wpmul2l pos (energy i))).
rewrite -EFinM lee_fin.
exact (ler_wpM2r (mulr_ge0 (andP small).1 (ltW (exprn_gt0 m lp))) cap).
Qed.
End InwardSelection.
