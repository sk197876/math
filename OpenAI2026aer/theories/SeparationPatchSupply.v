(** OpenAI (2026), Proposition 4.3. Apply the local
    configuration estimate on all comparison balls. *)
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
  SeparationScalarTransfer SeparationPatchMass SeparationPatchScale
  SeparationPatchWork SeparationAllowance SeparationAccuracy SeparationDepth
  SeparationEnvelope.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationPatchSupply.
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


Variables (D0 N0 J1 b t beta : R).
Local Notation c := ((1:R)/16).
Local Notation env := (@aer_separation_envelope R J1 t).
Local Notation rb := (@aer_separation_bottom R b t).
Local Notation depth := (@aer_separation_depth R N0 t).
Local Notation log := (@RealExponential.logarithm R).
Local Notation C := (@aer_separation_patch_constant R m D0 C1).
Local Notation tol := (@aer_separation_tolerance R C (b+log r) t).
Local Notation supp := (U `&` measure_support weight).
Local Notation dist v z := (aer_list_distance qp v (g z)).
Local Notation ready := (fun (x : Y) (u : R) => 0 < u <= 1 /\ cb x (4*u) `<=` Z).
Local Notation demand := (16+J1*(20*N0+7)+2*2 <= log t).
Local Notation radius := (fun x u => patch (map0 x) (r*u/2)).
Hypotheses (ms : is_measure sigma) (dn : 0 <= D0) (cn : 0 <= C1)
  (bp : 0 < beta) (bh : beta < 1/2) (bm : m%:R*beta < 1)
  (np : 0 <= N0) (jp : 0 <= J1) (t1 : 1 <= t)
  (price : demand) (poly : (log t)^+201 <= b) (bt : b <= t).
Hypothesis accuracy : forall i u,
  (i <= 2*depth+4)%N -> rb/t^+4 <= u ->
  let e := A1 D0*env i u in
  [ /\ 0 <= e <= t0, e/low <= 1/4, loss*e/low*(1+q%:R) <= 1/4 & 2^+m*e <= Num.min tc 1 ].
Hypothesis base : forall x u, ready x u ->
  aer_base_room S W phi psi V Z0 (map0 x) (2*(r*u/16)) h0 G0 L1.
Hypothesis frame : forall x u, ready x u ->
  aer_selection_frame S curved W1 Z0 DZ C2 (radius x u).

(** Source for [aer_separation_patch_supply]: blueprint
    eq:ct:majority-matching and eq:ct:bottom-sup. The
    power in the support estimate is bounded by one.
    This loses no power of the logarithm in the motion
    estimate since that estimate uses the majority. *)
Theorem aer_separation_patch_supply x u i :
  (i <= 2*depth+4)%N -> rb/t^+4 <= u -> ready x u ->
  (mass x u <= (D0*u^+m*env i u)%:E)%E ->
  exists v : listQ, maj (cell x (c*u)) v tol delta /\
    forall y, supp y -> cell x (c*u) (p y) -> dist v y <= Num.max 0 (Cb beta)*(r*u).
Proof.
move=> idx fixed good bound.
have [/andP[up u1] sub] := good.
have [small tiny gap cfg0] := @accuracy i u idx fixed.
rewrite le_min in cfg0; move/andP: cfg0=> [cfg0 emax].
have relax := @aer_separation_patch_tolerance R m D0 C1 r N0 J1 b t i u
  rp dn cn np jp t1 price poly bt idx fixed.
have [v [cfg1 _ cover]] := @aer_separation_patch_work R n m k A0 L0 S U
  tube Xi D curved V P W A Q phi psi M0 C0 geo chart cq qa cm dc dm L t0 r
  ow rl bounds law ap j q qp C1 delta tc C2 h0 G0 L1 Cp Cb W1 Z0 DZ
  cfg ln ln1 lh a Z rho sigma rp domain var transfer x u D0 (env i u) tol
  up u1 sub ms bound small tiny gap cfg0 (@base x u good) (@frame x u good) relax.
exists v; split=> // y hy near.
have eqn : cell x (c*u) = patch (map0 x) (r*u/16).
  rewrite -image_comp (@aer_separation_dilation_open R m a r rp).
  by have -> : r*(1/16*u) = r*u/16 by ring.
rewrite eqn in near.
have hi := cover beta bp bh bm y hy near.
have ep := mulr_ge0 (exprn_ge0 m (ler0n R 2)) (andP small).1.
have e1 := real_power_monotone ep emax bp.
rewrite real_power_one_base in e1.
have pu := mulr_gt0 rp up.
have bc : 0 <= Num.max 0 (Cb beta) by rewrite le_max lexx.
have top : Cb beta <= Num.max 0 (Cb beta) by rewrite le_max lexx orbT.
have pos := divr_ge0 (ltW pu) (ler0n R 16).
have bill := le_trans hi (ler_wpM2r (real_power_nonnegative _ _) (ler_wpM2r pos top)).
have le := ler_wpM2l (mulr_ge0 bc (divr_ge0 (ltW pu) (ler0n R 16))) e1.
rewrite mulr1 in le.
apply: (le_trans (le_trans bill le)); apply: (ler_wpM2l bc).
rewrite ler_pdivrMr //.
by apply: ler_peMr (ltW pu) _; rewrite ler1n.
Qed.
End SeparationPatchSupply.
