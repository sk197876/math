(** Calderón–Zygmund (1952), Chapter I. A compact primitive for
    the difference of the kernels at two scales. *)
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
From CalderonZygmund1952 Require Import CompactPartial PartialProducts
  KernelDilation ExteriorKernel RegularisedWeak.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GradientDilation.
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
Local Notation Id := (hom_of_linear (linear_id V)).
Variables (f k : V -> R) (h : R).

(** Source for [cz_smooth_dilate]: blueprint eq:weak:epsilon
    and OpenAI Lemma 2.4. Dilate both variables in a smooth map. *)
Lemma cz_smooth_dilate (s z : R) :
  smooth f -> smooth (fun x => z * f (s *: x)).
Proof.
move=> sf n.
have inside : forall p, True -> norm_domain_interior N (fun _ => True) p.
  by move=> p _; exists 1; split=> //; exact: ltr01.
have bound : norm_bounded_linear N N Id by exists 1; split; [exact: ler01|move=> v; rewrite mul1r].
have lin := norm_class_linear hN hN n inside bound.
exact (norm_class_scale z (norm_class_compose_on (fun _ _ => I)
  (norm_class_scale s lin) (sf n))).
Qed.

(** Source for [cz_gradient_difference]: OpenAI Lemma 2.4,
    blueprint eq:weak:epsilon. The degree of the primitive is
    one higher than the degree of the singular kernel. *)
Definition cz_gradient_difference x := (h^+m)^-1 * h * f (h^-1 *: x) - f x.

(** Source for [cz_gradient_supported]: blueprint eq:weak:support
    and OpenAI Lemma 2.4. Both evaluations give the exterior
    formula if the original point lies outside the unit ball. *)
Lemma cz_gradient_supported :
  (forall p s, 0 < s -> 1 < N p -> 1 < N (s *: p) ->
    f p = s^+m/s * f (s *: p)) ->
  0 < h -> h <= 1 -> cz_supported 1 cz_gradient_difference.
Proof.
move=> hom hp h1 x large.
have ip : 0 < h^-1 by rewrite invr_gt0.
have away : 1 < N (h^-1 *: x).
  rewrite inner_normZ (ger0_norm (ltW ip)) mulrC ltr_pdivlMr // mul1r.
  exact (le_lt_trans h1 large).
have eq := hom x h^-1 ip large away.
by rewrite exprVn invrK in eq; rewrite /cz_gradient_difference -eq subrr.
Qed.

(** Source for [cz_gradient_partial]: blueprint eq:weak:epsilon
    and OpenAI Lemma 2.4. Differentiate the compact primitive
    with its factor of h. *)
Lemma cz_gradient_partial (i : 'I_m) :
  smooth f -> cz_partial i f k -> 0 < h ->
  cz_partial i cz_gradient_difference (cz_kernel_difference_at k h).
Proof.
move=> sf pg hp x.
have [D df] := cz_smooth_derivative sf.
have dl := @cz_scaled_differential R m f x h^-1 ((h^+m)^-1 * h) _ (df _).
rewrite mulfK ?(gt_eqF hp) // in dl.
have dd := norm_differential_subtract hN hR dl (df x).
rewrite /cz_kernel_difference_at /cz_kernel_dilate -(cz_partial_value df pg).
have pa := norm_differential_partial hN hR dd i.
exact pa.
Qed.

End GradientDilation.
