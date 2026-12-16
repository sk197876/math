(** OpenAI (2026), Lemma 2.7. Estimates for the list
    chosen at the first step of the descent. See blueprint
    eq:lt:config-moment and eq:lt:config-sup. *)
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
  SelectionMeasure SelectionRoot SelectionRefined ConfigurationPowers DescentEstimates DescentTail DescentScale DescentBranch
  DescentExponent DescentRoot ConfigurationRefinement.
From Federer Require Import RealPower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConfigurationEstimates.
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
Variables (j q : nat) (C0 h0 b : R).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation low := (A0^-1*omega).
Local Notation high0 := (A0*omega).
Local Notation err B0 := (K+A0*((8+4*q%:R)*B0)).
Local Notation mass0 B0 := (q%:R*high0+err B0).
Local Notation M1 B0 := (mass0 B0 * b^+m).
Local Notation price := (omega*h0^+m).
Local Notation scalar B0 t := (aer_patch_count_law n m k A0 L0 B0 t).
Local Notation majority B0 delta K0 t :=
  (aer_patch_majority_law n m k A0 L0 j q (M1 B0) C0 B0 delta K0 t).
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
Variables (W1 : set X) (Z0 : E -> Hom E (R_n R j))
  (DZ : E -> Hom E (Hom E (R_n R j))).
Local Notation ON := (@euclidean_operator_norm R n j).
Local Notation g := (aer_height_coordinates S Z0).
Variables (G0 B0 h delta K0 t : R) (qp : (0 < q)%N).
Local Notation valid := (aer_selection_threshold n m k A0 L0 j q C0 h0 b B0 h delta K0 t).
Local Notation room I s := (aer_selection_room S V I s Z0 h0 G0).
Local Notation wrong := [set x | count x <> (q%:R)%:E].
Local Notation cfg psi :=
  (aer_patch_configuration V p P g qp psi low h (mass0 B0) K0 (K0+G0*h0)).
Local Notation sel psi :=
  (aer_patch_selection V p P g qp psi low h (mass0 B0) K0 (K0+G0*h0) tau).
Local Notation B0' := (@metric_open_ball R Y).
Variable psi : Y -> X.
Local Notation patch y r := (psi @` (B0' y r)).
Hypotheses (geo : aer_selection_tube k S Xi D curved V P)
  (md : (m <= n)%N) (ap : 0 < A0) (hp : 0 < h0) (gn : 0 <= G0)
  (constants : valid).
Variables (a : Y) (s d : R).
Local Notation root := (patch a s).
Local Notation inner := (patch a (s/2)).
Local Notation wide := (patch a (4*s)).
Local Notation family := (aer_chart_family A0 L0 h0 S V Z0 G0 psi a s).
Local Notation axes := (aer_selection_frame S curved W1 Z0 DZ C0 wide).
Local Notation maj := (aer_majority_configuration V p P g Ha).
Local Notation listQ := ('I_q -> R_n R j)%type.
Hypotheses (large : 40 <= b) (sp : 0 < s) (dn : 0 <= d) (dt : d <= t)
  (total : (tau wide <= (d*s^+m)%:E)%E).
Local Notation pow := (@real_power R).
Local Notation dist u x := (aer_list_distance qp u (g x)).
Local Notation supp := (U `&` measure_support weight).
Local Notation region r := (p @^-1` (patch a r)).
Local Notation Cp := (aer_configuration_moment_constant m b t K0 (K0+G0*h0) (mass0 B0)).
Local Notation Cb := (aer_configuration_sup_constant m b t K0 (K0+G0*h0)).

(** Source for [aer_configuration_sup]: blueprint eq:lt:config-sup.
    No Jacobian or density condition is imposed on x. *)
Definition aer_configuration_sup (r : R) (u : listQ) (C : R -> R) :=
  forall beta : R, 0 < beta -> beta < 1/2 -> m%:R*beta < 1 ->
  forall x, supp x -> region r x -> dist u x <= C beta * r * pow d beta.

(** Source for [aer_configuration_moments]: blueprint
    eq:lt:p-range and eq:lt:config-moment. Retain existence
    and finiteness of the integral as part of the estimate. *)
Definition aer_configuration_moments (r : R) (u : listQ) (C : R -> R) :=
  forall z : R, 2 < z -> m%:R*(1/2-1/z) < 1 ->
  exists w : R, [ /\ is_measure_integral (measure_restrict weight (region r))
      (real_total_integrand (fun x : X => pow (dist u x) z)) w%:E, 0 <= w &
    pow ((r^+m)^-1*w) z^-1 <= C z * r * Num.sqrt d ].

Variables (W : set X) (A : set Y) (phi : E -> T) (Q : set Y).
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cq : compact Q) (qa : Q `<=` A) (oq : B0' a (4*s) `<=` Q)
  (mp : (0 < m)%N) (charts : family) (frame : axes).

(** Source for [aer_configuration_estimates]: blueprint
    eq:lt:config-moment and eq:lt:config-sup. Apply the
    two estimates of the descent to the same initial list. *)
Theorem aer_configuration_estimates (u : listQ) :
  cfg psi a s d u ->
  aer_configuration_moments (s/2) u Cp /\ aer_configuration_sup (s/2) u Cb.
Proof.
move=> start.
have choose := aer_family_selection (tube:=tube) qp geo md ap hp gn constants charts frame.
have [mt bm] := aer_selection_energy tube geo.
have [cp cg] := aer_selection_coordinates tube geo frame.
have [one borel] := aer_selection_image chart cq qa.
have inj x y (hx : B0' a (4*s) x) (hy : B0' a (4*s) y) :=
  one x y (@oq _ hx) (@oq _ hy).
have meas y r (sub : B0' y r `<=` B0' a (4*s)) : measure_measurable tau (patch y r).
  apply: bm; apply: borel; last exact (open_borel_set (metric_open_ball_open y r)).
  by move=> x hx; exact (@oq _ (sub x hx)).
have bi : borel_set inner.
  apply: borel; last exact (open_borel_set (metric_open_ball_open a (s/2))).
  have hs : s/2 < s by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr ?ltr1n.
  have le : s <= 4*s by apply: (ler_peMl (ltW sp)); rewrite ler1n.
  move=> x hx; exact (@oq _ (lt_le_trans (lt_trans hx hs) le)).
destruct geo as [_ [_ [_ [_ [_ [integral _]]]]]].
have var := integral.1.
have mn := measure_pushforward_is_measure p (allard_local_weight_is_measure var).
destruct constants as [bn kp tr small rest].
have mn0 := aer_selection_mass_nonnegative m k q ap bn.
have kn := ltW kp.
have cn := addr_ge0 kn (mulr_ge0 gn (ltW hp)).
have tp := (andP tr).1.
split.
- move=> z z2 limit.
  have zp := lt_trans (ltr0n R 2) z2.
  have [ep eh em lt] := aer_configuration_exponent_range mp z2 limit.
  have raw := aer_descent_estimates mt var large sp dn tp total small choose mp mn0
    kn cn dt start ep eh em inj meas zp lt (aer_tube_open tube) bi cp cg.
  destruct raw as [w [wi wn estimate]].
  exists w; split=> //.
  exact (aer_configuration_normalisation sp wn estimate).
move=> beta ep eh em x sx ix.
have bound := aer_descent_sup mt mn large sp dn tp total small choose
  mp kn cn dt start ep eh em (conj sx ix).
by rewrite /aer_configuration_sup_constant -[_ * 2 * _]mulrA [2*(s/2)]mulrC divfK.
Qed.
End ConfigurationEstimates.
