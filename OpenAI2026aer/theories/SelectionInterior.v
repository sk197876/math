(** OpenAI (2026), Lemma 2.7. From a majority configuration
    to the first support bound on a selection chart. *)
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
  ScalarPropagation NormalList DescentPatch DescentGeometry SelectionChart SelectionLaws SelectionBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SelectionInterior.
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
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation low := (A0^-1*omega).
Local Notation high0 := (A0*omega).
Variables (I Z : set X) (s d B0 : R) (c : shape) (q : nat).
Local Notation err := (K+A0*((8+4*q%:R)*B0)).
Local Notation mass0 := (q%:R*high0+err).
Local Notation wrong := [set x | count x <> (q%:R)%:E].
Hypothesis sys0 : aer_selection_chart A0 L0 S I Z s c.
Variables (j : nat) (W1 : set X) (Z0 : E -> Hom E (R_n R j))
  (DZ : E -> Hom E (Hom E (R_n R j))) (C0 : R).
Local Notation ON := (@euclidean_operator_norm R n j).
Local Notation g := (aer_height_coordinates S Z0).
Variables (h0 G0 : R).
Local Notation NJ := (inner_norm (@euclidean_inner_productP R j)).
Local Notation supp := (U `&` measure_support weight).
Local Notation openB := (@metric_open_ball R X).

(** Source for [aer_selection_room]: blueprint lt:config,
    all support points. The ambient ball can cross the vertical
    boundary. Its part in the tube must project into the inner
    patch. *)
Definition aer_selection_room (I0 : set X) :=
  forall x, supp x -> I0 (p x) ->
    (forall y, openB x (2*(h0*s)) y -> U y -> I (p y)) /\
    (forall y, openB x (h0*s) y -> U y -> NJ (g x-g y) <= G0 * mdist x y).

Hypotheses (geo : aer_selection_tube k S Xi D curved V P)
  (frame : aer_selection_frame S curved W1 Z0 DZ C0 Z)
  (md : (m <= n)%N) (qp : (0 < q)%N) (ap : 0 < A0)
  (hp : 0 < h0) (gn : 0 <= G0) (bn : 0 <= B0).
Variables (delta K0 : R) (u : 'I_q -> R_n R j).
Local Notation rad := (K0*s*Num.sqrt d).
Local Notation safe := (q%:R*delta*high0+(err+K)*d < omega*h0^+m).
Local Notation dist x := (aer_list_distance qp u (g x)).

(** Source for [aer_selection_support]: blueprint lt:config,
    eq:lt:increment-sup. On a continuing ball use the assumed
    room and the mass bound outside the selected configuration. *)
Lemma aer_selection_support (I0 : set X) :
  0 <= delta -> 0 <= K0 -> 0 <= d -> d <= 1 ->
  ((R0 s)%:E * tau Z <= d%:E)%E ->
  aer_selected_patch k A0 S V P c s d B0 q ->
  aer_majority_configuration V p P g Ha I u rad delta ->
  aer_selection_room I0 -> safe ->
  forall x, supp x -> I0 (p x) -> dist x <= (K0 + G0*h0)*s.
Proof.
move=> dn kn d0 d1 energy chosen maj room small x sx ix.
have [near lip] := room _ sx ix.
destruct geo as [high [tensor [der [flat [curv [integral [stationary [proper smooth]]]]]]]].
destruct c as [W A phi psi C M0 Q].
destruct sys0 as [sys [cm [dc [dm [cq [qa [oq [ow [sp [sl [bounds [density [ei ez]]]]]]]]]]]]].
clear room.
cbn in ei,ez; subst I Z.
destruct chosen as [mp [rp [mr [rr [w result]]]]].
have low := aer_configuration_support high md tensor der flat integral proper smooth sys
  cm dc dm cq qa oq qp sp ap density d0 energy result stationary dn maj hp gn sx.2 near lip small.
apply: (le_trans low).
rewrite mulrDl -[G0*h0*s]mulrA lerD2r.
have sq := ler_wsqrtr d1; rewrite sqrtr1 in sq.
exact (ler_piMr (mulr_ge0 kn (ltW sp)) sq).
Qed.
Variables (psi : Y -> X) (y : Y) (h : R).
Local Notation patch r := (psi @` (@metric_open_ball R Y y r)).

(** Source for [aer_selection_continues]: blueprint lt:config,
    eq:lt:increment-two and eq:lt:increment-sup. Combine
    the estimates on a continuing ball in physical units. *)
Theorem aer_selection_continues :
  I = patch s -> 0 <= delta -> delta*high0 <= h ->
  0 <= K0 -> 0 <= d -> d <= 1 ->
  ((R0 s)%:E * tau Z <= d%:E)%E ->
  aer_selected_patch k A0 S V P c s d B0 q ->
  aer_majority_configuration V p P g Ha I u rad delta ->
  aer_selection_room (patch (s/2)) -> safe ->
  aer_patch_configuration V p P g qp psi low h mass0 K0 (K0+G0*h0) y s d u.
Proof.
move=> eq dn short kn d0 d1 energy chosen maj room small.
have [sp _] := aer_selection_inside sys0.
have /andP[lo hi] := aer_patch_volume_bounds sys0 ap.
have mass := aer_patch_mass_bound sys0 ap qp bn d1 chosen.
have supp0 := aer_selection_support dn kn d0 d1 energy chosen maj room small.
constructor=> //.
- by rewrite -eq.
- by rewrite -eq.
rewrite -eq; apply: (le_trans maj).
have en : (0 <= delta%:E)%E by rewrite lee_fin.
apply: (le_trans (lee_wpmul2l en hi)).
rewrite -EFinM lee_fin mulrA.
exact (ler_wpM2r (ltW (exprn_gt0 m sp)) short).
Qed.
End SelectionInterior.
