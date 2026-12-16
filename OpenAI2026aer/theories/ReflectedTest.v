(** OpenAI (2026), Lemma 2.4. Translated and reflected test
    functions in the gradient equation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import RealMetricBackground MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic FiniteSignedRealIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral.

From Federer Require Import EuclideanBallVolume EuclideanClosedBallVolume
  EuclideanLebesgueDimensions BorelRegularMeasureUP TopologicalBorel
  EuclideanClosedBallCompact.
From Federer Require Import TensorUP Hom FiniteCoordinates RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP NormClassOneUP NormRegularity
  NormDifferentialDirectional NormPartialDerivative NormRegularityBilinear
  NormDifferentialScalarProduct NormRegularityOperations NormDifferentialSubtraction
  FiniteNormEquivalence SmoothCompactSet NormCompactScalarSummability
  EuclideanDistributionMeasureContext CompactScalarKernelDirectional
  CompactScalarDirectionalIntegralZero EllipticMixedDirectionals.
From Federer Require Import NormDifferentialLinear ProductInnerDifferential
  NormDifferentialArithmetic.
From CalderonZygmund1952 Require Import CellIntegrals CompactPartial PartialProducts.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ReflectedTest.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation V := (R_n R m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation mv := (euclidean_lebesgue_is_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation smooth := (norm_class_all_orders hN hR (fun _ => True)).
Local Notation diff := (@has_norm_differential R V R^o N abs (fun _ => True)).
Local Notation field := (@is_norm_class_one_field R V R^o N abs (fun _ => True)).
Local Notation der := (@has_norm_partial_derivative R m R^o abs).
Local Notation cont f := (@norm_class_zero R V R^o N abs (fun _ => True) f).
Local Notation integral mu f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Local Notation L := (2 * (m%:R * omega)).
Local Notation Id := (hom_of_linear (linear_id V)).
Variables (f g : V -> R) (x : V).
Local Notation op := (@norm_domain_interior R V N (fun _ => True)).

(** Source for [aer_reflection_smooth]: blueprint lt:potential,
    eq:lt:gradient-equation. Reflect a smooth test about x/2. *)
Lemma aer_reflection_smooth :
  smooth f -> smooth (fun y => f (x-y)).
Proof.
move=> sf n.
have interior : forall y, True -> op y by move=> y _; exists 1; split=> //; exact: ltr01.
have bound : norm_bounded_linear N N Id by exists 1; split; [exact: ler01|move=> v; rewrite mul1r].
have ci := norm_class_linear hN hN n interior bound.
have cr := norm_class_subtract (norm_class_constant hN hN x n interior) ci.
exact (norm_class_compose_on (fun _ _ => I) cr (sf n)).
Qed.

(** Source for [aer_reflection_support]: blueprint lt:potential,
    eq:lt:new-potential-bounds. A reflected test has bounded support. *)
Lemma aer_reflection_support (s : R) :
  cz_supported s f -> cz_supported (N x+s) (fun y => f (x-y)).
Proof.
move=> off y far; apply: off.
have tri := inner_norm_triangle hB x (-(x-y)).
rewrite inner_normN subKr in tri; by lra.
Qed.

(** Source for [aer_reflection_partial]: blueprint lt:potential,
    eq:lt:gradient-equation. The derivative in the variable of
    integration has the opposite sign. *)
Lemma aer_reflection_partial (i : 'I_m) :
  smooth f -> cz_partial i f g ->
  cz_partial i (fun y => f (x-y)) (fun y => -g (x-y)).
Proof.
move=> sf pg y.
have interior : op y by exists 1; split=> //; exact: ltr01.
have bound : norm_bounded_linear N N Id by exists 1; split; [exact: ler01|move=> v; rewrite mul1r].
have di := norm_differential_linear hN hN interior bound.
have dr := norm_differential_subtract hN hN (norm_differential_constant hN hN x interior) di.
have [D df] := cz_smooth_derivative sf.
have dc := norm_differential_compose_on hN hN hR (fun _ _ => I) dr (df (x-y)).
have pa := norm_differential_partial hN hR dc i.
have id : (-Id) (e i) = -e i by [].
rewrite hom_compE sub0r id linearN in pa.
rewrite -(cz_partial_value df pg); exact pa.
Qed.

End ReflectedTest.
