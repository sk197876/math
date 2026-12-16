(** OpenAI (2026), Proposition 4.3. The volume
    hypothesis on a single patch. *)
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

From OpenAI2026aer Require Import SeparationConfiguration ListMatching.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationPatchMass.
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


Local Notation loss := (K+A0*(8*L)).
Local Notation tv q rho := (aer_chart_variation S V Q phi psi q rho).

Variables (j q : nat) (qp : (0 < q)%N) (C1 delta tc C2 h0 G0 L1 : R)
  (Cp Cb : R -> R) (W1 : set X) (Z0 : E -> Hom E (R_n R j))
  (DZ : E -> Hom E (Hom E (R_n R j))).
Local Notation g := (aer_height_coordinates S Z0).
Local Notation maj := (aer_majority_configuration V p P g Ha).
Local Notation listQ := ('I_q -> R_n R j)%type.
Local Notation v := (s/8).
Hypotheses (cfg : aer_fixed_chart_law n m k A0 L0 j C2 h0 G0 qp Cp Cb delta C1 tc)
  (ln : 0 <= L) (ln1 : 0 <= L1) (lh : 4*L1*h0 <= 1).

Local Notation energy := (fun Z => (coord (proj tilt) Z+coord (proj ref) Z)%E).
Local Notation total rho := (fun Z => (rho Z+coord (proj tilt) Z+coord (proj ref) Z)%E).

(** Source for [aer_separation_patch_mass]: blueprint
    eq:ct:cell-density. The same charge bounds the
    variation and the energy on the two open patches. *)
Lemma aer_separation_patch_mass (rho : set Y -> \bar R) y e :
  tv q rho -> cb y (20* l) `<=` Q ->
  (total rho (cb y (20* l)) <= (e* l^+m)%:E)%E ->
  [ /\ cb y (4*s) `<=` Q, (rho (ob y l) <= (e* l^+m)%:E)%E &
    (tau (wide y) <= (e* l^+m)%:E)%E ].
Proof.
move=> var room cap.
have [_ [_ [_ [_ [_ [integral _]]]]]] := geo.
have mt := @aer_weighted_image_measure R (bundle U) X V integral.1.1 F tilt
  (aer_tube_tilt_nonnegative tube).
have mr := @aer_weighted_image_measure R (bundle U) X V integral.1.1 F ref
  (@aer_tube_weight_nonnegative R n m S U Xi D curved).
have ms := measure_binary_addition_is_measure mt mr.
have coordm : is_measure energy.
  apply: measure_binary_addition_is_measure; apply: measure_pushforward_is_measure;
    apply: measure_restrict_is_measure; assumption.
have [mn [rn [mh [rh tvq]]]] := var.
have mv := aer_total_measure tvq.
have hr : l <= 20* l by apply: ler_peMl (ltW lp) _; rewrite ler1n.
have sub : cb y l `<=` cb y (20* l) by move=> z hz; exact (le_trans hz hr).
have subo : ob y l `<=` cb y (20* l) by move=> z hz; exact (sub _ (ltW hz)).
have eqn : 4*s = 20* l by ring.
have full : (tau (wide y) <= energy (cb y (20* l)))%E.
  rewrite /energy !(aer_compact_coordinate_mass chart qa) (setIidr room).
  apply: (measure_mono ms).
  by move=> _ [z hz <-]; exists z=> //; rewrite -eqn; exact (ltW hz).
rewrite -addeA in cap.
have vr : (rho (ob y l) <= (e* l^+m)%:E)%E.
  apply: (le_trans (measure_mono mv subo)); apply: le_trans cap.
  by rewrite -{1}(adde0 (rho _)); apply: leeD (lexx _) (measure_nonnegative coordm _).
have en : (tau (wide y) <= (e* l^+m)%:E)%E.
  apply: (le_trans full); apply: le_trans cap.
  by rewrite -{1}(add0e (energy _)); apply: leeD (measure_nonnegative mv _) (lexx _).
have fit : cb y (4*s) `<=` Q by rewrite eqn.
by split.
Qed.

(** Source for [aer_separation_raised_majority]: blueprint
    eq:ct:majority-matching. The good fibres for the
    finer tolerance remain good for the coarser one. *)
Lemma aer_separation_raised_majority (Z : set X) (u : listQ) e f :
  maj Z u e delta -> e <= f -> maj Z u f delta.
Proof.
move=> bound le.
apply: le_trans bound; apply: (measure_mono (@hausdorff_measure_is_measure R X m)).
move=> z [inside bad]; split=> //.
move=> [size [points [entries close]]]; apply: bad.
by split=> //; exists points; split=> //; exact (aer_matches_mono close le).
Qed.

(** Source for [aer_separation_patch_configuration]: blueprint
    ct:new-matching and eq:ct:bottom-sup. Use the same
    configuration for transport and for all support points. *)
Theorem aer_separation_patch_configuration (rho : set Y -> \bar R) y e f :
  tv q rho -> cb y (20* l) `<=` Q -> 0 <= e <= t0 ->
  e/low <= 1/4 -> loss*e/low*(1+q%:R) <= 1/4 -> 2^+m*e <= tc ->
  (total rho (cb y (20* l)) <= (e* l^+m)%:E)%E ->
  aer_base_room S W phi psi V Z0 y (2*v) h0 G0 L1 ->
  aer_selection_frame S curved W1 Z0 DZ C2 (patch y s) ->
  C1*v*Num.sqrt (2^+m*e) <= f ->
  exists u : listQ, [ /\ maj (patch y v) u f delta,
    aer_configuration_moments S V Z0 qp psi y (2^+m*e) v u Cp &
    aer_configuration_sup S V Z0 qp psi y (2^+m*e) v u Cb ].
Proof.
move=> var room small test gap high cap base frame relax.
have [fit vr en] := aer_separation_patch_mass var room cap.
have [u [hit moments sup]] := @aer_separation_configuration R n m k A0 L0 S U
  tube Xi D curved V P W A Q phi psi M0 C0 geo chart cq qa cm dc dm L t0 r l
  ow large rl bounds law ap lp j q qp C1 delta tc C2 h0 G0 L1 Cp Cb W1 Z0 DZ
  cfg ln ln1 lh rho y e var fit small test gap high vr en base frame.
by exists u; split=> //; exact (aer_separation_raised_majority hit relax).
Qed.
End SeparationPatchMass.
