(** Calderón–Zygmund (1952), Chapter I. The trace of the
    regularised differential and its integral. *)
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
  KernelDilation ExteriorKernel RegularisedWeak GradientDilation CellIntegrals.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GradientTrace.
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
Variables (G : 'I_m -> V -> R) (A : 'I_m -> 'I_m -> V -> R)
  (eta : V -> R) (a : R).
Local Notation W h j := (cz_gradient_difference (G j) h).
Local Notation K h i j := (cz_kernel_difference_at (A i j) h).
Local Notation rho h := (cz_kernel_dilate h eta).

(** Source for [cz_newtonian_field]: OpenAI Lemma 2.4 and
    blueprint eq:weak:L2. The trace of the symmetric differential
    is a nonnegative smoothing kernel of positive mass. *)
Record cz_newtonian_field : Prop := {
  cz_field_smooth : forall j, smooth (G j);
  cz_matrix_smooth : forall i j, smooth (A i j);
  cz_field_partial : forall i j, cz_partial i (G j) (A i j);
  cz_field_symmetric : forall i j, A i j = A j i;
  cz_field_exterior : forall j p s, 0 < s -> 1 < N p -> 1 < N (s *: p) ->
    G j p = s^+m/s * G j (s *: p);
  cz_matrix_exterior : forall i j, cz_exterior_kernel (A i j);
  cz_field_trace : forall p, \sum_i A i i p = eta p;
  cz_trace_nonnegative : forall p, 0 <= eta p;
  cz_trace_supported : cz_supported 1 eta;
  cz_trace_integral : int eta a;
  cz_trace_mass : 0 < a
}.

Hypothesis nf : cz_newtonian_field.
Variables (h : R) (hp : 0 < h) (h1 : h <= 1).

(** Source for [cz_field_difference]: OpenAI Lemma 2.4 and
    blueprint eq:weak:support. The primitive of each column is
    smooth with support in the unit ball. *)
Lemma cz_field_difference (j : 'I_m) :
  [ /\ smooth (W h j), cz_supported 1 (W h j) &
    forall i, cz_partial i (W h j) (K h i j) ].
Proof.
have sf := cz_field_smooth nf j.
split.
- move=> n.
  exact (norm_class_subtract (cz_smooth_dilate h^-1 ((h^+m)^-1*h) sf n) (sf n)).
- exact (cz_gradient_supported (cz_field_exterior nf j) hp h1).
by move=> i; exact (cz_gradient_partial sf (cz_field_partial nf i j) hp).
Qed.

(** Source for [cz_trace_difference]: OpenAI Lemma 2.4 and
    blueprint eq:weak:L2. Dilation commutes with the trace. *)
Lemma cz_trace_difference (x : V) :
  \sum_i K h i i x = rho h x - eta x.
Proof.
by rewrite /cz_kernel_difference_at /cz_kernel_dilate sumrB -mulr_sumr
  !(cz_field_trace nf).
Qed.

(** Source for [cz_dilated_integral]: OpenAI Lemma 2.4 and
    blueprint eq:weak:L2. Integrate the divergence of the
    compact primitive to recover the mass at every scale. *)
Lemma cz_dilated_integral : int (rho h) a.
Proof.
have zero (i : 'I_m) : int (K h i i) 0.
  have [sw ow pw] := cz_field_difference i.
  exact (cz_partial_integral_zero (sw 1%N) ow (pw i)).
have zi := @cz_sum_integral R X vol mv [the finType of 'I_m]
  (fun i => K h i i) (fun _ => 0) zero.
have eq : (fun x => \sum_i K h i i x + eta x) = rho h.
  by apply: funext=> x; rewrite cz_trace_difference subrK.
have both := real_total_integral_add mv zi (cz_trace_integral nf).
by rewrite eq big1 // add0r in both.
Qed.

End GradientTrace.
