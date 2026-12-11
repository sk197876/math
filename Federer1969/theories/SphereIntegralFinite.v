(** Federer (1969), 5.2.9, p. 545, for a finite-dimensional normed space
    V, the case used in 5.2.11, p. 548 (V = Hom(R^q, R^q) or R^q). A
    normed space with a finite basis is separable and complete, so the
    separability and completeness hypotheses of [federer_5_2_9] and
    [federer_5_2_9_homogeneous] are discharged here. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology normedtype.
From Federer Require Import Hom RealNormUP NormMetric LinearBasis
  FiniteNormMetricPolish FiniteCoordinates EuclideanInnerProduct InnerProductUP
  InnerNorm InnerMetric GrassmannAbbreviations HilbertFormCompactness
  NormRegularity CompleteMetricUP VectorDaniellHypotheses HausdorffMeasure
  PartialFunctionUP PartialFunctionBasic MeasureVectorIntegralUP RealPower
  RealExponentialSealed EssentialHomogeneityUP SphereIntegralKernel
  SphereIntegralHomogeneous.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Federer529Finite.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) (m - 1)).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation log := (@RealExponential.logarithm R).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Local Notation Vm := (real_norm_metric_space hNV).
Variable k : nat.
Variable e : 'I_k -> V.
Hypothesis he : is_basis e.

(** Source for [federer_5_2_9_finite]: Federer 5.2.9, p. 545, first
    assertion, for V with a finite basis. *)
Theorem federer_5_2_9_finite (lambda alpha beta : R) (phi : R -> R)
    (T : X -> V) :
  -1 < lambda ->
  (forall s, s != 0 ->
    phi s = real_power `|s| lambda * (alpha + beta * log `|s|)) ->
  norm_class_all_orders hN hNV punctured T ->
  exists K : X -> V, norm_class_all_orders hN hNV punctured K /\
    forall x, x != 0 -> is_measure_vector_integral H
      (partial_function_total (fun u =>
        ((if pselect (N u = 1) then phi (dot x u) *: T u else 0) : Vm)))
      (K x).
Proof.
apply: federer_5_2_9; first exact: finite_norm_metric_separable he.
exact: finite_norm_metric_complete he.
Qed.

(** Source for [federer_5_2_9_homogeneous_finite]: Federer 5.2.9,
    p. 545, last sentence, for V with a finite basis. *)
Theorem federer_5_2_9_homogeneous_finite (lambda alpha beta : R)
    (phi : R -> R) (T K : X -> V) :
  -1 < lambda ->
  (forall s, s != 0 ->
    phi s = real_power `|s| lambda * (alpha + beta * log `|s|)) ->
  norm_class_all_orders hN hNV punctured T ->
  (beta = 0 \/ exists k : int, lambda = (2 * k)%:~R) ->
  (forall x, x != 0 -> is_measure_vector_integral H
    (partial_function_total (fun u =>
      ((if pselect (N u = 1) then phi (dot x u) *: T u else 0) : Vm)))
    (K x)) ->
  is_essentially_homogeneous_kernel N lambda K.
Proof.
apply: federer_5_2_9_homogeneous.
  exact: finite_norm_metric_separable he.
exact: finite_norm_metric_complete he.
Qed.
End Federer529Finite.
