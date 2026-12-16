(** OpenAI (2026), Lemma 2.5. Estimate the comparison error
    by the mass of tilt and curvature on the open image. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra.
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ProjectedComparison.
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
Variable B : set X.
Hypotheses (compactB : compact B) (bs : B `<=` S).
Variable P : E -> H.
Hypothesis smooth : is_norm_class_one_field N N U p P.
Local Notation count := (@aer_density_count R n m U V p P).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation e := (aer_tube_tilt tube).
Local Notation l := (@aer_tube_weight R n m S U Xi D curved).
Local Notation M := ((2:R)^+m).
Local Notation K := (M*(1+M*k^+2)).
Local Notation nu := (measure_pushforward p (@local_varifold_weight R n m U V)).
Local Notation proj w := (measure_pushforward F (measure_with_density V (real_total_integrand w))).

(** Source for [aer_count_real_natural]: blueprint eq:lt:count-exception.
    Choose zero as the value of the real representative at
    a point where the extended count is infinite. *)
Lemma aer_count_real_natural (y : X) :
  exists j : nat, fine (count y) = j%:R.
Proof.
case: (ltP (count y) +oo)%E=> fin.
- by have [j eq] := (aer_density_count_integer fin).2; exists j; rewrite eq.
have eq : count y = +oo%E by apply/eqP; rewrite eq_le fin leey.
by exists 0%N; rewrite eq.
Qed.

(** Source for [aer_projected_base_measurable]: blueprint st:measures.
    Take the inverse image under the projection on the local bundle. *)
Lemma aer_projected_base_measurable (Z : set X) :
  borel_set Z -> measure_measurable nu Z.
Proof.
move=> bz.
apply: (@pushforward_measurable_from_preimage R L X V F Z).
exact (aer_projected_measurable integral.1 smooth bz).
Qed.

(** Source for [aer_projected_comparison]: blueprint eq:lt:count-area.
    Lemma 2.3(4) applies on B. In its error terms only the
    two measures of Z enter. *)
Theorem aer_projected_comparison (Z : set X) (b : R) :
  borel_set Z -> Z `<=` B -> (proj e Z + proj l Z <= b%:E)%E ->
  forall (g : X -> line) (C : R), is_borel_function g -> 0 <= C ->
    (forall y, `|g y| <= C) -> (forall y, ~ Z y -> g y = 0) ->
    exists u w : R, [ /\ int nu g u,
      is_measure_subset_integral Ha S
        (real_total_integrand (fun y => g y * fine (count y))) w%:E &
      `|u-w| <= K*b*C ].
Proof.
move=> bz zb mass g C bg cn bound off.
have var := integral.1.
have cf : continuous F := aer_projected_continuous smooth.
have en := aer_tube_tilt_nonnegative tube.
have ln := @aer_tube_weight_nonnegative R n m S U Xi D curved.
have me : is_measure (proj e) := aer_weighted_image_measure var.1 F en.
have ml : is_measure (proj l) := aer_weighted_image_measure var.1 F ln.
have ez := aer_weighted_image_borel var.1 var.2 cf en bz.
have lz := aer_weighted_image_borel var.1 var.2 cf ln bz.
have outside y (ny : ~ B y) : g y = 0 by apply: off=> zy; exact (ny (zb y zy)).
have cmp := (aer_density_comparison tube high mn tensor dh flat integral proper
  compactB bs smooth).2 g C bg cn bound outside.
destruct cmp as [u [w [d [t [ui wi di ti bd]]]]].
exists u,w; split=> //.
have pair := aer_scalar_error_pair me ml ez lz mass cn bound off di ti.
have kn : 0 <= K by apply: mulr_ge0; [exact: exprn_ge0|apply: addr_ge0];
  [exact: ler01|apply: mulr_ge0; [exact: exprn_ge0|exact: sqr_ge0]].
rewrite -mulrA.
exact (le_trans bd (ler_wpM2l kn pair)).
Qed.
End ProjectedComparison.
