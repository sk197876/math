(** OpenAI (2026), Lemma 2.7. The prescribed integer on the
    enlarged ball. See blueprint lt:scalar and lt:config. *)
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

Section SelectionInteger.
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

(** Source for [aer_patch_selection_unique]: blueprint lt:scalar.
    Selections with different error bounds on the same chart
    give the same integer. *)
Lemma aer_patch_selection_unique (c : shape) (r e f B1 B2 : R) (q1 q2 : nat) :
  aer_selected_patch k A0 S V P c r e B1 q1 ->
  aer_selected_patch k A0 S V P c r f B2 q2 -> q1 = q2.
Proof.
move=> first second.
destruct first as [m1 [r1 [n1 [p1 [w1 one]]]]].
destruct second as [m2 [r2 [n2 [p2 [w2 two]]]]].
have eq := EFin_inj (etrans (esym (aer_ball_volume one)) (aer_ball_volume two)).
subst w2.
exact (aer_ball_unique one (aer_ball_exception two)).
Qed.

(** Source for [aer_enlarged_integer]: blueprint lt:config,
    first hypothesis. It suffices that the integer was selected
    by Lemma 2.5 or occurs on at least half the inner patch. *)
Definition aer_enlarged_integer (c : shape) :=
  (exists e B1, aer_selected_patch k A0 S V P c (4*s) e B1 q) \/
  (Ha wide <= (2:R)%:E * Ha (wide `&` [set x | count x = (q%:R)%:E]))%E.

(** Source for [aer_initial_integer]: blueprint lt:config,
    selection at the root. Identify a new selection made with
    the constants fixed for the descent. *)
Theorem aer_initial_integer (c : shape) (q' : nat) :
  aer_selection_chart A0 L0 S wide (patch a (4*(4*s))) (4*s) c ->
  aer_enlarged_integer c ->
  aer_selected_patch k A0 S V P c (4*s) d B0 q' -> q = q'.
Proof.
move=> chart [[e [B1 first]]|many] picked.
- exact (aer_patch_selection_unique first picked).
destruct constants as [bn kp tr small [dr short u v pay]].
have hp0 := le_trans (mulr_ge0 (ltW (andP dr).1)
  (mulr_ge0 (ltW ap) (ltW (euclidean_unit_ball_volumeE R m).2))) short.
have b1 := le_trans (ltac:(by rewrite ler1n) : 1 <= (40:R)) large.
have less := le_lt_trans (lerD (ler_peMr hp0 (exprn_ege1 m b1)) (lexx _)) small.
have value := (pay _ dn dt).1.
have cut : 2*(A0*(2*(B0*d))) < low.
  by rewrite mulr_natl mulr2n; exact (le_lt_trans (lerD value value) less).
have [pos _] := aer_selection_inside chart.
have lo := (andP (aer_patch_volume_bounds chart ap)).1.
have hi := aer_patch_inner_error chart picked.
have nn : (0 <= (2:R)%:E)%E by rewrite lee_fin.
case: (eqVneq q q')=> // /eqP ne.
have bad : (Ha (wide `&` [set x | count x = (q%:R)%:E]) <=
    Ha (wide `&` [set x | count x <> (q'%:R)%:E]))%E.
  apply: (measure_mono (@hausdorff_measure_is_measure R X m))=> x [ix eq].
  split=> // eq'; apply: ne; apply/eqP; rewrite -(@eqr_nat R).
  by apply/eqP; exact (EFin_inj (etrans (esym eq) eq')).
have clash := le_trans (le_trans lo many) (lee_wpmul2l nn (le_trans bad hi)).
rewrite -EFinM lee_fin [((4*s)^+m)*_]mulrC [2*(_*((4*s)^+m))]mulrA
  (ler_pM2r (exprn_gt0 m pos)) in clash.
by rewrite (lt_geF cut) in clash.
Qed.
(** Source for [aer_enlarged_selection]: blueprint lt:scalar
    and lt:config. Use the same energy bound at both radii,
    dividing by the appropriate power of the radius each time. *)
Theorem aer_enlarged_selection (c : shape) :
  aer_selection_chart A0 L0 S wide (patch a (4*(4*s))) (4*s) c ->
  aer_enlarged_integer c ->
  (tau (patch a (4*(4*s))) <= (d*s^+m)%:E)%E ->
  aer_selected_patch k A0 S V P c (4*s) d B0 q /\
  (tau wide <= (d*s^+m)%:E)%E.
Proof.
move=> chart known defect.
have [pos sub] := aer_selection_inside chart.
have [mt _] := aer_selection_energy tube geo.
split; last exact (le_trans (measure_mono mt sub) defect).
have rp := exprn_gt0 m pos.
have ip : (0 <= (R0 (4*s))%:E)%E by rewrite lee_fin invr_ge0 ltW.
have en : ((R0 (4*s))%:E * tau (patch a (4*(4*s))) <= d%:E)%E.
  have le : s <= 4*s by apply: (ler_peMl (ltW sp)); rewrite ler1n.
  have more := ler_wpM2l dn (lerXn2r m (ltW sp) (ltW pos) le).
  have high : (tau (patch a (4*(4*s))) <= (d*(4*s)^+m)%:E)%E.
    by apply: (le_trans defect); rewrite lee_fin.
  apply: (le_trans (lee_wpmul2l ip high)).
  by rewrite -EFinM mulrCA mulVf ?gt_eqF // mulr1.
have [bn kp tr small [dr short [ts [st count0]] v pay]] := constants.
have [q' picked] := count0 S U tube Xi D curved V P _ _ (4*s) d c geo chart
  dn (le_trans dt st) en.
by rewrite (aer_initial_integer chart known picked).
Qed.
End SelectionInteger.
