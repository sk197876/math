(** OpenAI (2026), Lemma 2.7. The part of the varifold
    outside the neighbourhood of a majority configuration. *)
From mathcomp Require Import all_boot all_fingroup all_order all_algebra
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
  MultiplierScale MultiplierGradient.

From Federer Require Import NonnegativeSum NonnegativeSumSupport NonnegativeSumCountable
  MeasureCharacteristicIntegral MeasureAlmostBasic BorelFamilyBasic.
From OpenAI2026aer Require Import ScalarEnergy.

From Federer Require Import CharacteristicBorel RadonBorelRegularity
  SummableRealArithmetic LatticeL1ApproximationLaws HausdorffClosedCoverAgreement.

From Federer Require Import MeasureSplit MeasureFiniteUnionBound.
From OpenAI2026aer Require Import NormalList ListMatching ConfigurationFibre MissingArea.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConfigurationOutside.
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
Variable S : set X.
Variable U : set X.
Variable k : R.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation F := (fun z : L => p (pos z)).
Hypothesis tube : @aer_nearest_tube R n m S U k.

Hypotheses (high : @is_euclidean_submanifold R n m 3 S)
  (mn : (m <= n)%N).

Variable Xi : E -> J.
Variable D : E -> H.
Variable curved : bool.
Hypotheses (tensor : @aer_reference_tensor R n m S Xi)
  (dh : @aer_tangential_derivative R n m S (aer_mean_field Xi) D)
  (flat : curved = false -> forall y, S y -> forall u v, Xi y u v = 0).
Variable V : set L -> \bar R.
Hypotheses (integral : is_local_integral_varifold V)
  (proper : @aer_proper_on_support R n m U V p S).
Variable P : E -> H.
Hypothesis smooth : is_norm_class_one_field N N U p P.
Local Notation count := (@aer_density_count R n m U V p P).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation nu := (measure_pushforward p (@local_varifold_weight R n m U V)).
Local Notation proj w := (measure_pushforward F (measure_with_density V (real_total_integrand w))).
Local Notation Jp z := (@image_bundle_jacobian R n m P (inc z)).
Local Notation points := (@aer_counted_points R n m U V P).
Local Notation e := (aer_tube_tilt tube).
Local Notation l := (@aer_tube_weight R n m S U Xi D curved).
Local Notation M := ((2:R)^+m).
Local Notation coef := (M*(1+M*k^+2)).
Local Notation mu := (@local_varifold_weight R n m U V).
Variables (j q : nat) (g : X -> R_n R j) (u : 'I_q -> R_n R j).
Variable qp : (0 < q)%N.
Local Notation dist x := (aer_list_distance qp u (g x)).
Variables (r delta : R) (T0 : set X).
Local Notation good := (aer_matching_fibre V p P g u r).

(** Source for [aer_good_entry_distance]: blueprint lt:config,
    all support points. The enumeration covers each counted
    point, irrespective of its multiplicity. *)
Lemma aer_good_entry_distance x : good (p x) -> points x -> dist x <= r.
Proof.
move=> [_ [a [ea [sigma close]]]] tx.
have [i eq] := aer_entry_covers ea (conj (erefl (p x)) tx).
have [h [_ near]] := aer_list_nearest qp u (g x).
have hi := close i; rewrite eq in hi.
exact (le_trans (near (sigma i)) hi).
Qed.

(** Source for [aer_configuration_outside]: blueprint lt:config,
    all support points. Take a Borel hull of the bad fibres
    before applying the area formula over the remaining part
    of the compact patch. *)
Theorem aer_configuration_outside (K Z O : set X) (b : R) :
  compact K -> K `<=` S -> T0 `<=` K -> K `<=` Z ->
  (proj e Z + proj l Z <= b%:E)%E ->
  aer_majority_configuration V p P g Ha T0 u r delta ->
  borel_set O -> (forall x, O x -> U x -> T0 (p x) /\ r < dist x) ->
  exists B0 : set X, [/\ B0 `<=` T0, (Ha B0 <= delta%:E * Ha T0)%E &
    (mu O <= nu B0 + (coef*b)%:E)%E].
Proof.
move=> ck ks tk kz mass majority bo far.
have [Y [sub [by' same]]] := borel_regular_cover (@hausdorff_measure_borel_regular R X m)
  (T0 `&` ~` good).
pose B0 := T0 `&` Y.
pose D0 := K `\` Y.
have bk := closed_borel_set (compact_closed (@metric_hausdorff R X) ck).
have bd := borel_family_difference (borel_sets_family X) bk by'.
have dk : D0 `<=` K by move=> x [kx _].
have miss x (ox : O x) (dx : D0 (p x)) : ~ points x.
  move=> tx; have [tp away] := far x ox tx.1.
  have ok : good (p x) by apply: contrapT=> no; exact (dx.2 (sub _ (conj tp no))).
  by move: away; rewrite ltNge (aer_good_entry_distance ok tx).
have cut := aer_missing_mass high mn tensor dh flat integral proper smooth ck ks dk bd bo miss kz mass.
exists B0; split; first exact (@subIsetl X T0 Y).
- apply: (le_trans (measure_mono (@hausdorff_measure_is_measure R X m) (@subIsetr X T0 Y))).
  by rewrite -same.
have cover : pos @^-1` O `<=` (F @^-1` B0) `|` ((F @^-1` D0) `&` (pos @^-1` O)).
  move=> z oz; have [tp _] := far (pos z) oz (set_valP z).
  case: (pselect (Y (F z)))=> yz.
  - by left; split.
  right; split=> //; split=> //; exact (tk _ tp).
exact (le_trans (measure_binary_cover integral.1.1 cover) (leeD (lexx _) cut)).
Qed.
End ConfigurationOutside.
