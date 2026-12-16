(** OpenAI (2026), Lemmas 2.5 and 2.7. Bounds in the
    physical coordinates of a selection chart. *)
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
  ScalarPropagation NormalList DescentPatch DescentGeometry SelectionChart.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SelectionBounds.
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

(** Source for [aer_patch_volume_bounds]: blueprint
    eq:st:scaled-volume. Make the two uniform density
    constants explicit. *)
Lemma aer_patch_volume_bounds :
  0 < A0 -> ((low*s^+m)%:E <= Ha I <= (high0*s^+m)%:E)%E.
Proof.
move=> ap.
destruct c as [W A phi psi C M0 Q].
destruct sys0 as [sys [cm [dc [dm [cq [qa [oq [ow [sp [sl [bounds [density [ei ez]]]]]]]]]]]]].
cbn in ei,ez; subst I Z.
have [v [eq /andP[lo hi]]] := aer_physical_volume sys cq qa cm dc dm oq sp ap density.
rewrite eq [s^+m*v]mulrC !lee_fin.
have rn := ltW (exprn_gt0 m sp).
by apply/andP; split; apply: ler_wpM2r.
Qed.

(** Source for [aer_patch_inner_error]: blueprint lt:scalar
    and lt:config. Restrict the error in the count from the
    intermediate to the inner ball. *)
Lemma aer_patch_inner_error :
  aer_selected_patch k A0 S V P c s d B0 q ->
  (Ha (I `&` wrong) <= (s^+m*(A0*(2*(B0*d))))%:E)%E.
Proof.
move=> chosen.
destruct c as [W A phi psi C M0 Q].
destruct sys0 as [sys [cm [dc [dm [cq [qa [oq [ow [sp [sl [bounds [density [ei ez]]]]]]]]]]]]].
cbn in ei,ez; subst I Z.
destruct chosen as [mp [rp [mr [rr [w result]]]]].
have bq : ball `<=` Q by move=> x bx; apply: oq; apply: (lt_trans bx); rewrite ltr1n.
apply: (aer_scalar_physical_error sys qa bq sp).
apply: (le_trans _ (aer_ball_error result)).
apply: (measure_mono mr)=> x [bx bad]; split=> //.
by apply: (lt_trans bx); rewrite ltr1n.
Qed.

(** Source for [aer_patch_mass_bound]: blueprint lt:config,
    eq:lt:increment-two. Apply the scalar mass bound on the
    whole inner patch for energy at most one. *)
Lemma aer_patch_mass_bound :
  0 < A0 -> (0 < q)%N -> 0 <= B0 -> d <= 1 ->
  aer_selected_patch k A0 S V P c s d B0 q ->
  (nu I <= (mass0*s^+m)%:E)%E.
Proof.
move=> ap qp bn small chosen.
destruct c as [W A phi psi C M0 Q].
destruct sys0 as [sys [cm [dc [dm [cq [qa [oq [ow [sp [sl [bounds [density [ei ez]]]]]]]]]]]]].
cbn in ei,ez; subst I Z.
destruct chosen as [mp [rp [mr [rr [w result]]]]].
have hi := aer_physical_mass sys cq qa cm dc dm oq sp qp result ap density
  (@subset_refl X (psi @` ball)) ler01 (ltac:(by rewrite mul1e)).
rewrite [q%:R*1]mulr1 [s^+m * _]mulrC in hi.
have mn := exprn_ge0 m (ler0n R 2).
have kn := mulr_ge0 mn (addr_ge0 ler01 (mulr_ge0 mn (sqr_ge0 k))).
have en : 0 <= err.
  apply: addr_ge0=> //; apply: mulr_ge0; first exact (ltW ap).
  exact (mulr_ge0 (addr_ge0 (ler0n R 8) (mulr_ge0 (ler0n R 4) (ler0n R q))) bn).
apply: (le_trans hi); rewrite lee_fin.
apply: ler_wpM2r; first exact (ltW (exprn_gt0 m sp)).
by rewrite lerD2l; exact (ler_piMr en small).
Qed.
End SelectionBounds.
Section InheritedCount.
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

(** Source for [aer_selection_inside]: blueprint lt:config,
    eq:st:scaled-volume. Compare the inner and outer balls
    before applying the count estimate. *)
Lemma aer_selection_inside : 0 < s /\ I `<=` Z.
Proof.
destruct c as [W A phi psi C M0 Q].
destruct sys0 as [sys [cm [dc [dm [cq [qa [oq [ow [sp [sl [bounds [density [ei ez]]]]]]]]]]]]].
cbn in ei,ez; subst I Z.
split=> // y [x ux <-]; exists x=> //.
by apply: (lt_trans ux); rewrite ltr1n.
Qed.

(** Source for [aer_patch_count_inherited]: blueprint lt:config,
    continuing balls. The count from the parent and the integer
    selected on the child coincide by the overlap estimate of
    Lemma 2.5. *)
Theorem aer_patch_count_inherited (b h : R) (q' : nat) :
  0 < A0 -> h*b^+m+h < low -> A0*(2*(B0*d)) <= h ->
  (Ha (Z `&` wrong) <= (h*(b*s)^+m)%:E)%E ->
  aer_selected_patch k A0 S V P c s d B0 q' -> q = q'.
Proof.
move=> ap small short few chosen.
have [sp sub] := aer_selection_inside.
have bound := (andP (aer_patch_volume_bounds sys0 ap)).1.
have mass := aer_patch_inner_error sys0 chosen.
have mh := @hausdorff_measure_is_measure R X m.
have first : (Ha (I `&` wrong) <= (h*(b*s)^+m)%:E)%E.
  apply: (le_trans _ few); apply: (measure_mono mh)=> x [ix nx].
  exact (conj (sub x ix) nx).
apply: (@aer_scalar_overlap R m n count I I q q').
apply: (le_lt_trans (leeD first mass)); rewrite setIid.
apply: (lt_le_trans _ bound).
rewrite -EFinD lte_fin exprMn [h * _]mulrA [s^+m * _]mulrC -mulrDl.
rewrite ltr_pM2r ?exprn_gt0 //.
exact (le_lt_trans (lerD (lexx _) short) small).
Qed.
End InheritedCount.
