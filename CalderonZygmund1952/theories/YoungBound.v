(** Calderón–Zygmund (1952), Chapter I. The square bound for
    convolution with a kernel having an integrable majorant. *)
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
From Federer Require Import StieltjesDistributionFunction BorelFunctionUP BorelFiniteRealProduct.
From CalderonZygmund1952 Require Import CellIntegrals CompactPartial ScalarConvolution ConvolutionFubini.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section YoungBound.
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
Local Notation line := (real_line_metric R).
Local Notation borel f := (@is_borel_function X [the topologicalType of line] f).
Local Notation apply_k k f g := (forall x : V, int (fun y => k (x-y)*f y) (g x)).

(** Source for [cz_young_point]: blueprint eq:weak:L2.
    Young's numerical inequality for a signed kernel c with
    a nonnegative majorant q. *)
Lemma cz_young_point (a b c q t : R) :
  `|c| <= q ->
  (2*a*b)*(c*t) <= b^+2*q + a^+2*(q*t^+2).
Proof.
move=> high.
have nn := le_trans (normr_ge0 _) high.
have num : 2*`|a*b*t| <= b^+2+a^+2*t^+2.
  have zero := sqr_ge0 (`|b| - `|a*t|).
  rewrite sqrrB -!normrX (ger0_norm (sqr_ge0 b)) (ger0_norm (sqr_ge0 (a*t))) exprMn in zero.
  rewrite mulrAC normrM; nra.
have step := ler_pM (normr_ge0 c) (mulr_ge0 (ler0n R 2) (normr_ge0 _)) high num.
have eq : (2*a*b)*(c*t) = c*(2*(a*b*t)) by ring.
have ne : `|c*(2*(a*b*t))| = `|c|*(2*`|a*b*t|).
  by rewrite !normrM (ger0_norm (ler0n R 2)).
rewrite eq; apply: (le_trans (ler_norm _)).
rewrite ne; apply: (le_trans step).
by rewrite mulrDr [q*b^+2]mulrC [q*(a^+2*t^+2)]mulrCA.
Qed.

Variables (f k q : V -> R) (a : R).

(** Source for [cz_young_value]: blueprint eq:weak:L2.
    Integrate the numerical inequality at one fixed centre.
    The coefficient a is the integral of the majorant. *)
Lemma cz_young_value (b d : R) :
  0 < a -> (forall y, `|k y| <= q y) ->
  int q a -> int (fun y => k y*f y) b ->
  int (fun y => q y*(f y)^+2) d -> b^+2 <= a*d.
Proof.
move=> ap dom qi bi di.
have left := @real_total_integral_scale R X vol mv _ _ (2*a*b) bi.
have right := real_total_integral_add mv
  (@real_total_integral_scale R X vol mv _ _ (b^+2) qi)
  (@real_total_integral_scale R X vol mv _ _ (a^+2) di).
have cmp := real_total_integral_le mv left right (fun y => cz_young_point a b (f y) (dom y)).
rewrite -(ler_pM2l ap).
by move: cmp; nra.
Qed.

End YoungBound.
