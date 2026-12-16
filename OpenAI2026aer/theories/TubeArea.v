(** OpenAI (2026), Lemma 2.3(3), blueprint lt:jacobian.
    Area formula for the nearest point projection. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  HausdorffMeasure MeasureUP MeasureIntegralUP ExtendedRealOrderTopology
  BorelFunctionUP BorelFunctionBasic TopologicalBorel MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds.
From Federer Require Import MeasureBasic MeasurePushforward MeasureAlmostUP MeasureAlmostBasic
  MeasureNullModification MeasureSupportUP MeasureSupport MeasureSupportLaws RadonSupport
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP.
From Allard Require Import AllardCompactnessStatement AllardLocalIntegralDensity
  AllardLocalLimitStationary.
From OpenAI2026aer Require Import BorelJacobian.

From Federer Require Import MeasureIntegralGraphEquivalence RealTotalCharacteristicBounds
  MeasureSummableFiniteValues SummableRealFunctionUP CharacteristicFunctionUP
  CharacteristicFunctionSealed CharacteristicBorel MeasurableRealEmbedding
  MeasureNonnegativeLowerIntegral MeasureIntegralBounds MeasureIntegralUniqueness MeasurableFunctionUP NonnegativeSum RealMetricBackground
  EuclideanLinearJacobian.
From Allard Require Import AllardImageVarifoldMaps AllardLocalVarifoldOpenRestriction.
From OpenAI2026aer Require Import LocalArea FibreCount.
From OpenAI2026aer Require Import ProjectionMass CountIntegral FiniteCount.
From Federer Require Import NormRegularity.
From Federer1959 Require Import NearestPointContinuity.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteMeanCurvature.
From OpenAI2026aer Require Import NearestTube TubeJacobian.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section TubeArea.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation H := (@hausdorff_measure R X m).
Local Notation N := (inner_norm hB).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation pos := (fun z : L => pt (inc z)).
Variables (S : set X) (k : R).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation nu := (measure_pushforward p mu).
Local Notation J D := (@image_bundle_jacobian R n m D).
Local Notation F := (fun z : L => p (pos z)).
Local Notation M := ((2:R)^+m)%R.
Hypotheses (mn : (m <= n)%N) (tube : @aer_nearest_tube R n m S U k).

(** Source for [aer_nearest_weight_bound]: blueprint lt:jacobian,
    item:lt:jac:formula. Choose the second fundamental form and
    its trace at the nearest point. *)
Theorem aer_nearest_weight_bound (D : X -> Hom E E) :
  is_norm_class_one_field N N U p D ->
  forall z : L, (0 <= J D (inc z) <= M)%R.
Proof.
move=> smooth z.
have uz : U (pos z) := set_valP z.
have d := norm_class_one_differential smooth uz.
have surface := aer_tube_manifold tube.
have sy := aer_tube_range tube uz.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S _ surface sy.
have [h [mean _]] := @allard_2_5_2_finite_mean_curvature R n m S _ b surface sy form.
pose proof (@aer_tube_jacobian R n m S U k tube (pos z) uz (D (pos z)) d b h
  form mean mn (inc z).2) as jac.
by case: jac=> _ bounds _ _.
Qed.

Hypotheses (integral : is_local_integral_varifold V)
  (proper : @aer_proper_on_support R n m U V p S).

(** Source for [aer_tube_area]: blueprint lt:jacobian,
    item:lt:jac:count. Choose a single multiplicity for all Borel
    functions. The multiplicity vanishes off the image of U.
    Hausdorff measure may therefore be taken over the ambient space. *)
Theorem aer_tube_area :
  exists (D : X -> Hom E E) (A : nat -> set X) (c : nat -> nat),
    let f := @aer_fibre_count R X X p A c in
    [ /\ is_norm_class_one_field N N U p D,
      aer_sheets V A c,
      is_measure_measurable_function H (partial_function_total
        (fun y => (f y : extended_real_line R))),
      measure_almost_everywhere H [set y | exists d : nat, f y = (d%:R : R)%:E] &
      forall g : X -> extended_real_line R, is_borel_function g ->
        (forall y, 0 <= g y) ->
        exists a, is_measure_integral V (partial_function_total
          (fun z : L => (g (F z) * (J D (inc z))%:E : extended_real_line R))) a /\
        is_measure_integral H (partial_function_total
          (fun y => (g y * f y : extended_real_line R))) a ].
Proof.
have op := aer_tube_open tube.
have [var [c [A [posc inside measurable rect series]]]] := integral.
have sheets : aer_sheets V A c by constructor.
have [D smooth] := (@norm_class_firstP R E E N N
  (inner_norm_real_norm hB) (inner_norm_real_norm hB) U p).1 (aer_nearest_class_one tube).1.
exists D,A,c; split=> //.
- exact (@aer_count_measurable R n m U V var p D op smooth A c mn sheets).
- have M0 : (0 < M)%R by rewrite exprn_gt0.
  have bound z := (andP (aer_nearest_weight_bound smooth z)).2.
  exact (@aer_count_natural_ae R n m U V var p D op smooth A c mn sheets M M0 bound
    S (@aer_tube_range _ _ _ _ _ _ tube) proper).
move=> g bg g0.
exact (@aer_area_formula R n m U V p D smooth op g bg g0 A c mn var sheets).
Qed.
End TubeArea.
