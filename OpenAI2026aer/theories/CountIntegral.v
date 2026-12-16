(** OpenAI (2026), Lemma 2.3(3), blueprint lt:jacobian.
    Measurability and local summability of the fibre count. *)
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
From OpenAI2026aer Require Import ProjectionMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section CountIntegral.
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
Hypothesis var : allard_local_varifold V.
Variables (p : X -> X) (D : X -> Hom E E).
Local Notation nu := (measure_pushforward p mu).
Local Notation J := (@image_bundle_jacobian R n m D).
Local Notation F := (fun z : L => p (pos z)).
Hypotheses (op : open U) (smooth : is_norm_class_one_field N N U p D).
Variables (A : nat -> set X) (c : nat -> nat).
Local Notation count := (@aer_fibre_count R X X p A c).
Hypotheses (mn : (m <= n)%N) (sheets : aer_sheets V A c).

(** Source for [aer_projected_continuous]: blueprint st:measures,
    eq:st:measures. Compose the projection with the position map. *)
Lemma aer_projected_continuous : continuous F.
Proof.
move=> z Z hz.
have posc := @aer_position_continuous R n m U.
exact (posc z (p @^-1` Z)
  (@aer_class_one_continuous_at R n U p D smooth (pos z) (set_valP z) Z hz)).
Qed.

(** Source for [aer_projected_measurable]: blueprint st:measures,
    eq:st:measures. *)
Lemma aer_projected_measurable (B : set X) :
  borel_set B -> measure_measurable V (F @^-1` B).
Proof.
move=> bb; apply: (borel_regular_borel_measurable var.1 (radon_borel_regular var.1 var.2)).
exact: (borel_function_preimage (continuous_borel_function aer_projected_continuous) bb).
Qed.

(** Source for [aer_count_measurable]: blueprint lt:jacobian,
    item:lt:jac:count. Use the constant function one in the area
    formula. *)
Lemma aer_count_measurable :
  is_measure_measurable_function H (partial_function_total
    (fun y => (count y : extended_real_line R))).
Proof.
pose g := fun _ : X => (1 : extended_real_line R).
have bg : is_borel_function g by apply: continuous_borel_function; exact: cst_continuous.
have g0 y : 0 <= g y by rewrite /g lee_fin ler01.
have [a [_ target]] := @aer_area_formula R n m U V p D smooth op g bg
  g0 A c mn var sheets.
have eqn : (fun y => (g y * count y : extended_real_line R)) = count.
  by apply: funext=> y; rewrite /g mul1e.
by rewrite eqn in target; exact: target.1.
Qed.
Variable M : R.
Hypotheses (M0 : (0 < M)%R) (bound : forall z : L, (J (inc z) <= M)%R).
Variable B : set X.
Local Notation chi := (@CharacteristicFunction.value R X B).
Local Notation law := (@CharacteristicFunction.laws R X B).
Hypothesis bb : borel_set B.

(** Source for [aer_count_integral_bound]: blueprint lt:jacobian,
    item:lt:jac:count, last display. Test the area formula with the
    characteristic function of B. *)
Theorem aer_count_integral_bound :
  exists a, [ /\ is_measure_integral V
      (real_total_integrand (fun z => (chi (F z) * J (inc z))%R)) a,
    is_measure_integral H (partial_function_total
      (fun y => ((chi y)%:E * count y : extended_real_line R))) a &
    0 <= a <= M%:E * nu B ].
Proof.
pose g := fun y => ((chi y)%:E : extended_real_line R).
have bg : is_borel_function g :=
  borel_function_composition ((@borel_iff_characteristic_borel R X B).1 bb)
    (continuous_borel_function (@real_extended_embedding_continuous R)).
have chi0 y : (0 <= chi y)%R.
  case: (pselect (B y))=> hy.
  - by rewrite (characteristic_on_set law hy) ler01.
  by rewrite (characteristic_off_set law hy).
have g0 y : 0 <= g y by rewrite /g lee_fin.
have [a [source target]] := @aer_area_formula R n m U V p D smooth op g bg
  g0 A c mn var sheets.
pose f := fun z : L => (chi (F z) * J (inc z))%R.
have fi : is_measure_integral V (real_total_integrand f) a.
  apply: (@measure_integral_graph_equivalent R L V _ _ _ _ source)=> z t.
  by rewrite real_total_integrand_graph /f /g EFinM.
exists a; split=> //; apply/andP; split.
- have f0 z : (0 <= f z)%R := mulr_ge0 (chi0 _) (euclidean_linear_jacobian_nonnegative _ _).
  rewrite -(@measure_lower_integral_unique R L V _ _ a
    (measure_lower_integral_specification V _) fi.2.2).
  exact: (measure_lower_integral_nonnegative var.1 (real_total_nonnegative_almost var.1 f0)).
apply: (@real_total_integral_supported_upper_bound R L V var.1 (F @^-1` B)
  f a M (aer_projected_measurable bb) M0 fi).
- by move=> z hz; rewrite /f (characteristic_on_set law hz) mul1r; exact: bound.
by move=> z hz; rewrite /f (characteristic_off_set law hz) mul0r.
Qed.
(** Source for [aer_count_integral_finite]: blueprint lt:jacobian,
    item:lt:jac:compare, first two assertions. *)
Theorem aer_count_integral_finite :
  nu B < +oo ->
  exists a : R, [ /\ is_measure_integral V
      (real_total_integrand (fun z => (chi (F z) * J (inc z))%R)) a%:E,
    is_measure_integral H (partial_function_total
      (fun y => ((chi y)%:E * count y : extended_real_line R))) a%:E &
    0 <= a%:E <= M%:E * nu B ].
Proof.
move=> fin.
have [a [i j /andP [a0 am]]] := aer_count_integral_bound.
have fn : nu B \is a fin_num.
  rewrite ge0_fin_numE //; exact: measure_nonnegative (local_varifold_weight_is_measure var) _.
have fa : a \is a fin_num.
  rewrite ge0_fin_numE //; apply: le_lt_trans am _.
  by rewrite -(fineK fn) -EFinM ltry.
by exists (fine a); rewrite (fineK fa); split=> //; rewrite a0 am.
Qed.
End CountIntegral.
