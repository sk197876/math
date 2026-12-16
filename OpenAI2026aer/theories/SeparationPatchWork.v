(** OpenAI (2026), Proposition 4.3. The configuration
    on a ball of the induction in the rescaled parameters. *)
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

From OpenAI2026aer Require Import InwardScalarCells InwardSelection ChartVariation
  CompactCoordinates SeparationInteger ContactMassOrder SeparationSelection FixedChartConfiguration DilationRoom ConfigurationEstimates.

From OpenAI2026aer Require Import SeparationConfiguration ListMatching SeparationDilation
  SeparationScalarTransfer SeparationPatchMass SeparationPatchScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationPatchWork.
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
Variables (L t0 r : R).
Hypotheses (ow : open W) (rl : r <= L0)
  (bounds : aer_base_metric_bounds A M0 Q r A0 L0)
  (law : aer_patch_count_law n m k A0 L0 L t0)
  (ap : 0 < A0).
Local Notation low := (A0^-1*euclidean_unit_ball_volume R m).
Local Notation loss := (K+A0*(8*L)).
Local Notation tv q rho := (aer_chart_variation S V Q phi psi q rho).

Variables (j q : nat) (qp : (0 < q)%N) (C1 delta tc C2 h0 G0 L1 : R)
  (Cp Cb : R -> R) (W1 : set X) (Z0 : E -> Hom E (R_n R j))
  (DZ : E -> Hom E (Hom E (R_n R j))).
Local Notation g := (aer_height_coordinates S Z0).
Local Notation maj := (aer_majority_configuration V p P g Ha).
Local Notation listQ := ('I_q -> R_n R j)%type.
Hypotheses (cfg : aer_fixed_chart_law n m k A0 L0 j C2 h0 G0 qp Cp Cb delta C1 tc)
  (ln : 0 <= L) (ln1 : 0 <= L1) (lh : 4*L1*h0 <= 1).

Variables (a : T) (Z : set Y) (rho sigma : set Y -> \bar R).
Hypothesis rp : 0 < r.
Local Notation map0 := (aer_base_dilation a r).
Local Notation test := (fun z : Y => psi (map0 z)).
Local Notation val0 := (fun Z0 => (rho Z0+coord (proj tilt) Z0+coord (proj ref) Z0)%E).
Local Notation mass x u := ((((r^+m)^-1)%:E * sigma (cb x (4*u)%R))%E).
Local Notation cell z u := (test @` (ob z u)).
Local Notation A1 D0 := ((10:R)^+m*D0).
Hypotheses (domain : map0 @` Z `<=` Q) (var : tv q rho)
  (transfer : forall x u, sigma (cb x u) = val0 (cb (map0 x) (r*u))).

(** Source for [aer_separation_patch_work]: blueprint
    ct:new-matching and eq:ct:motion-budget. The projection
    on the parameter plane has already been rescaled. The
    list, the heights and the moments are physical. *)
Theorem aer_separation_patch_work (x : Y) (u D0 g0 f : R) :
  let e := A1 D0*g0 in let l := r*u/10 in let v := r*u/16 in
  0 < u -> u <= 1 -> cb x (4*u) `<=` Z ->
  is_measure sigma ->
  (mass x u <= (D0*u^+m*g0)%:E)%E ->
  0 <= e <= t0 -> e/low <= 1/4 -> loss*e/low*(1+q%:R) <= 1/4 ->
  2^+m*e <= tc ->
  aer_base_room S W phi psi V Z0 (map0 x) (2*v) h0 G0 L1 ->
  aer_selection_frame S curved W1 Z0 DZ C2 (patch (map0 x) (r*u/2)) ->
  C1*v*Num.sqrt (2^+m*e) <= f ->
  exists w : listQ, [ /\ maj (cell x ((1/16)*u)) w f delta,
    aer_configuration_moments S V Z0 qp psi (map0 x) (2^+m*e) v w Cp &
    aer_configuration_sup S V Z0 qp psi (map0 x) (2^+m*e) v w Cb ].
Proof.
move=> e l v up u1 sub ms cap small tiny gap cfg0 base frame relax.
have zp := mulr_gt0 rp up.
have lp : 0 < l := divr_gt0 zp (ltr0n R 10).
have lim : r*u <= r by rewrite -[r in _ <= r]mulr1 (ler_pM2l rp).
have [half twice factor coeff] := @aer_separation_patch_scales R m D0 (r*u) g0.
have large : 5* l <= r.
  rewrite half; apply: le_trans lim; rewrite ler_pdivrMr //.
  by apply: ler_peMr (ltW zp) _; rewrite ler1n.
have little : cb x (2*u) `<=` cb x (4*u).
  by move=> y hy; apply: (le_trans hy); rewrite (ler_pM2r up) ler_nat.
have room : cb (map0 x) (20* l) `<=` Q.
  rewrite twice mulrCA -(@aer_separation_dilation_closed R m a r rp x (2*u)).
  by move=> _ [y hy <-]; apply: domain; exists y=> //; exact (sub _ (little _ hy)).
have bill : (val0 (cb (map0 x) (20* l)%R) <= (e* l^+m)%:E)%E.
  rewrite twice mulrCA -transfer coeff.
  apply: (@aer_separation_inverse_volume R m r rp _ u D0 g0).
  apply: le_trans cap; apply: lee_wpmul2l (measure_mono ms little).
  by rewrite lee_fin invr_ge0 (ltW (exprn_gt0 m rp)).
have law0 := @aer_separation_patch_configuration R n m k A0 L0 S U
  tube Xi D curved V P W A Q phi psi M0 C0 geo chart cq qa cm dc dm L t0 r l
  ow large rl bounds law ap lp j q qp C1 delta tc C2 h0 G0 L1 Cp Cb W1 Z0 DZ
  cfg ln ln1 lh rho (map0 x) e f var room small tiny gap cfg0 bill.
rewrite factor half in law0.
have eqn : cell x ((1/16)*u) = patch (map0 x) v.
  rewrite -image_comp (@aer_separation_dilation_open R m a r rp).
  by rewrite /v; have -> : r*(1/16*u) = r*u/16 by ring.
by rewrite eqn; exact (law0 base frame relax).
Qed.
End SeparationPatchWork.
