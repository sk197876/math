(** OpenAI (2026), Section 5.4. Selection at every time of a run. *)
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

From OpenAI2026aer Require Import SeparationConfiguration SeparationPatchMass
  SelectionBounds ProjectedBorel ContactCombination WeightedImage FluxPatchVolume.
From OpenAI2026aer Require Import ExcessConfigurationPatch ExcessConcentric.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP
  CoveringFamilyLaws EuclideanMetricSeparability MeasureUP MeasureBasic
  MeasureIntegralUP MeasureIntegralComparison PartialExtendedOrderLoci
  MeasureAlmostUP MeasureAlmostBasic SummableRealFunctionUP SummableRealArithmetic
  StieltjesDistributionFunction RealTotalCharacteristicBounds TopologicalBorel
  CharacteristicFunctionUP CharacteristicFunctionSealed MeasureCharacteristicIntegral
  RealMetricBackground MetricProductBackground MetricSubsetBackground
  InnerNormedTopology RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP RealPowerNaturalHausdorff RealPowerExponentOrder RealPowerSuccessor.
From OpenAI2026aer Require Import GaussianKernel ContactCell ContactGaussian ContactHeatKernel ContactRoom
  ContactBorelSource ContactTransfer ContactMeasure ChargeKernel ChargeRadius
  ChargeTests ChargePeriodic ChargePeriodised ContactWeight ChargeMass FluxWindowMass ExcessRun ExcessScalarUse FluxTiltPrice.

From OpenAI2026aer Require Import FluxPlacement FluxPlacementBalls.

From OpenAI2026aer Require Import ExcessConfigurationLaw
  ExcessAdjusted ExcessConfigurationBudget ExcessConfigurationScale ExcessListPair.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessConfigurationSeries.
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
Variables (k A0 : R).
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
Variables (Q : set Y) (phi : E -> T) (psi : T -> E).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r (psi @` Q))).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation patch y r := (psi @` (ob y r)).
Local Notation low := (A0^-1* euclidean_unit_ball_volume R m).
Local Notation top := (A0* euclidean_unit_ball_volume R m).
Local Notation tv q rho := (aer_chart_variation S V Q phi psi q rho).
Local Notation total rho := (@aer_contact_total R Y rho (coord (proj tilt)) (coord (proj ref))).

Variables (j q : nat) (qp : (0 < q)%N) (C1 delta : R)
  (Cp Cb : R -> R) (Z0 : E -> Hom E (R_n R j)).
Local Notation g := (aer_height_coordinates S Z0).
Local Notation maj := (aer_majority_configuration V p P g Ha).
Local Notation listQ := ('I_q -> R_n R j)%type.
Variable rho : set Y -> \bar R.
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation log0 := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation period := (16*1:R).
Local Notation mid := (@aer_contact_midpoint R m period).
Local Notation avg := (@aer_contact_average R m (@aer_contact_gaussian R m period)).
Local Notation hZ := (@euclidean_inner_productP R j).
Local Notation Z := (inner_metric_space hZ).
Local Notation finite := (@aer_contact_finite_measure R [the metricType R of Y]).
Variables (y x : Y) (l : R).
Local Notation back := (@aer_flux_return R m y l).
Local Notation mu := (@aer_flux_placed R m y l (total rho)).
Local Notation G := (fun s => avg mu (x,s)).
Local Notation W0 := (fun t => exp0 t^+2* G (exp0 t)).
Variables (v b T0 F0 L0 e : R) (A0' I : line -> line).
Local Notation a0 := (F0^+2).
Hypothesis run : @aer_excess_run R v b T0 a0 10 F0 L0 A0' W0 e I.
Local Notation level := (fun t => 2*t-log0 (I t)).
Local Notation price := (@aer_excess_configuration_cost R m L0).
Variables (t M d0 : R).
Local Notation s := (exp0 t).
Local Notation d1 := (M*exp0 (-level t)).
Local Notation adj := (@aer_excess_adjusted R).
Local Notation r := (fun u => l*(u*s)).
Local Notation cfg := (@aer_excess_configuration R n m A0 S U V P psi j q qp
  C1 delta Cp Cb Z0 (back x)).
Local Notation law := (@aer_excess_configuration_law R n m k A0 S U tube Xi D curved V P
  Q phi psi l j q qp C1 delta Cp Cb Z0 rho d0).
Local Notation path := (fun t => v <= t <= e).
Local Notation scale := (fun u : listQ => (fun i => (l^-1 *: u i : Z))).
Local Notation diff a := (8*C1*a^+9*Num.sqrt (s^+2*exp0 (-a))).
Local Notation d a := (exp0 (-adj a)).
Local Notation paid := (fun a : R =>
  (let b0 := 32*a*s in
    [ /\ 2*b0 <= 1, 0 < l*b0 <= l, cb (back x) (4*(l*b0)) `<=` Q &
      (total rho (cb (back x) (4*(l*b0))) <= (d a*(l*b0)^+m)%:E)%E ])).
Hypotheses (lp : 0 < l) (room : cb y (4* l) `<=` Q) (close : mdist mid x <= 1)
  (fm : finite mu) (cp : 0 < L0) (high : exp0 b <= 1) (it : path t)
  (tp : 0 < T0) (logT : log0 T0 <= F0/2) (large : 256 <= F0)
  (mn : 0 <= M) (pm : price <= M) (cost : M*4^+8 <= F0) (tiny : exp0 (-F0) <= d0)
  (supply : law).

Local Lemma excess_configuration_allowance a :
    a0 <= a <= level t ->
    [ /\ 1 <= a, 32*(4*a) <= exp0 F0, M*4^+8 <= a^+8,
      0 <= d a <= d0 & 0 <= d1 <= d a ].
Proof.
move=> /andP[low0 hi].
have at0 : a <= T0 by have := le_trans hi (andP (aer_excess_run_levels run it)).2;
  move: tp; lra.
have [first _ lower _ wide] :=
  @aer_excess_adjusted_room R T0 F0 a tp logT large low0 at0.
have one : 1 <= a by move: large; lra.
have ap := lt_le_trans ltr01 one.
have power : a <= a^+8 by rewrite -[leLHS]expr1;
  exact (ler_weXn2l one (isT : (1 <= 8)%N)).
have allow := le_trans cost (le_trans first power).
split=> //.
- apply/andP; split; first exact (ltW (real_exponential_positive laws _)).
  by apply: (le_trans _ tiny); rewrite real_exponential_order lerN2.
apply/andP; split; first exact (mulr_ge0 mn (ltW (real_exponential_positive laws _))).
have m0 := le_trans (ler_peMr mn (exprn_ege1 8 (ler1n R 4))) allow.
have m1 := le_trans m0 (ler_weXn2l one (isT : (8 <= 16)%N)).
rewrite (aer_excess_adjusted_cost ap).
apply: (le_trans (ler_wpM2r (ltW (real_exponential_positive laws _)) m1)).
by apply: (ler_wpM2l (exprn_ge0 _ (ltW ap))); rewrite real_exponential_order lerN2.
Qed.

(** Source for [aer_excess_configuration_at_time]: blueprint ex:barrier.
    Fix the small list using the precise level at this time. *)
Theorem aer_excess_configuration_at_time : exists u, cfg (l*s) d1 u.
Proof.
have low0 := (andP (aer_excess_run_levels run it)).1.
have [one wide _ /andP[_ dd] /andP[nn le]] :=
  excess_configuration_allowance (introT andP (conj low0 (lexx _))).
have [_ short fit bound] := @aer_excess_configuration_inner R m (total rho)
  y x l v b T0 a0 F0 L0 e A0' I run Q t (level t) M lp room close fm cp high it
  (lexx _) one wide pm.
rewrite mul1r in short fit bound.
exact (@supply _ _ _ (mulr_gt0 lp (real_exponential_positive laws _))
  short fit (introT andP (conj nn (le_trans le dd))) bound).
Qed.

Hypotheses (hn : 0 <= top) (dp : 0 < delta) (small : 2*top*4^+m*delta < low)
  (cn : 0 <= C1).

(** Source for [aer_excess_configuration_series]: blueprint
    ex:initialization and eq:ex:transition. The initial
    estimate uses the threshold as lower level. At later
    times use the full level of the envelope. *)
Theorem aer_excess_configuration_series a (u : listQ) :
    a0 <= a <= level t -> cfg (l*s) d1 u ->
    paid a /\ exists w, cfg (r (2*a)) (d a) w /\
      aer_matches (scale u) (scale w) (diff a).
Proof.
move=> levels first.
have [one wide enough small0 /andP[_ cheap]] := excess_configuration_allowance levels.
have at0 := (andP levels).2.
have bound := @aer_excess_configuration_outer R m (total rho)
  y x l v b T0 a0 F0 L0 e A0' I run Q t a M lp room close fm cp high it
  at0 one wide mn pm enough.
split.
- exact (@aer_excess_separated_budget R m (total rho)
    y x l v b T0 a0 F0 L0 e A0' I run Q t a M lp room close fm cp high it
    at0 one wide mn pm enough).
have sp := real_exponential_positive laws t.
have lists z (iz : 1 <= z <= 2*a) : exists w, cfg (r z) (d a) w.
  have /andP[z1 z2] := iz.
  have cap : 1 <= z <= 4*a by rewrite z1; lra.
  have [_ short fit paid0] := bound z cap.
  exact (@supply _ _ _ (mulr_gt0 lp (mulr_gt0 (lt_le_trans ltr01 z1) sp))
    short fit small0 paid0).
have step : 1 <= 2*a <= 2*a by rewrite lexx; lra.
have [w last] := lists (2*a) step.
exists w; split=> //.
apply: (@aer_excess_list_pair R n m U V p P j q g Ha (@hausdorff_measure_is_measure R X m)
  low top delta [the metricType R of Y] psi hn dp small (back x) l s C1 a lp sp cn one
  d1 u w cheap (aer_excess_configuration_list first) (aer_excess_configuration_list last)).
move=> z iz; have [b0 hit] := lists z iz.
by exists b0; exact (aer_excess_configuration_list hit).
Qed.
End ExcessConfigurationSeries.
