(** OpenAI (2026), Lemma 7.2. Comparison with a frame at the centre. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import TensorUP RealNormUP Hom Bilinear NormRegularity NormDifferentialUP
  NormClassOneUP NormDifferentialLocal NormDifferentialChain NormDifferentialLinear
  NormDifferentialDirectional NormDifferentialFiniteCalculus ProductInnerDifferential NormHigherDifferentialUP
  NormHigherDifferentialFields NormHigherDifferentialUnique NormCompactFunctionBound
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearZero
  ContinuousMultilinearNorm ContinuousMultilinearEvaluationBound
  ConcatenatedFamilies MultilinearArguments MultilinearSuccessorArguments
  NormMetric.
From Federer Require Import NormMetricScaleContinuity RealMetricBackground
  ContinuousMultilinearOne NormHigherDifferentialFirst NormOperatorNormUP
  InnerNorm InnerMetric InnerProductUP InnerProductLaws HomInner
  HomInnerCoordinates GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates EuclideanHomOperator EuclideanLinearJacobian EuclideanLinearMaps
  NormRegularityOperations ContinuousOperatorUP ScalarNormalizationRegularity
  NormRegularityLocal FiniteNormMetricCompactness HomSpaceNormTopology InnerNormInequalities.
From Federer Require Import InnerConvex InnerNormDifferential
  NormConvexHullDiameter NormDifferentialSubtraction NormDifferentialConvexBound.
From Federer Require Import EuclideanRectangularAdjoint CoareaAdjointBound AdjointLaws.

From OpenAI2026aer Require Import ContactDual.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitGauge.
Variables (R : realType) (m n : nat).
Local Notation T := (R_n R m).
Local Notation V := (R_n R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation Y := (inner_metric_space hA).
Local Notation X := (inner_metric_space hB).
Variable j : nat.
Local Notation Z0 := (R_n R j).
Local Notation hZ := (@euclidean_inner_productP R j).
Local Notation BZ := (@euclidean_inner_product R j).
Local Notation NZ := (inner_norm hZ).
Local Notation GZ := (inner_norm_real_norm hZ).
Local Notation ZH := (Hom V Z0).
Local Notation ZN := (@euclidean_operator_norm R n j).
Local Notation ZG := (@euclidean_operator_norm_is_norm R n j).
Local Notation ZV := (Hom Z0 V).
Local Notation oz := (@euclidean_operator_norm R j n).
Local Notation gz := (@euclidean_operator_norm_is_norm R j n).
Local Notation adj := (@euclidean_rectangular_adjoint R j n).

Local Notation op := (continuous_operator_norm_laws (@euclidean_hom_operator_space R j n)).


Variables (A : set Y) (k : R) (G : T -> ZV) (DG : T -> Hom T ZV).
Hypotheses (kn : 0 <= k) (convex : is_inner_convex A)
  (dg : is_norm_class_one_field NT oz A G DG)
  (der : forall y, A y -> forall u v, N (DG y u v) <= k*NT u*NZ v)
  (iso : forall y, A y -> forall v w, B (G y v) (G y w) = BZ v w).

(** Source for [aer_failure_split_length]: blueprint eq:st:gauge. *)
Lemma aer_failure_split_length (u : T) : A u -> forall v, N (G u v) = NZ v.
Proof.
move=> au v.
have same : N (G u v)^+2 = NZ v^+2 by rewrite !inner_norm_sqr (@iso _ au).
by have eqn := congr1 Num.sqrt same; rewrite !sqrtr_sqr
  !(ger0_norm (inner_norm_nonnegative _ _)) in eqn.
Qed.

(** Source for [aer_failure_split_gauge]: blueprint ce:failed
    and eq:st:gauge. Apply the derivative bound to the
    actual displacement before estimating the distance
    of its coordinates from a fixed vector. *)
Theorem aer_failure_split_gauge (u a : T) (x : V) :
    A u -> A a -> k*NT (u-a) <= 1/16 -> range (G u) x ->
    forall t, N (x-G a t) <= N x/16+NZ (adj (G u) x-t).
Proof.
move=> au aa small [v _ <-] t.
have bd y (ay : A y) : exists D : Hom T ZV, has_norm_differential NT oz A G y D /\
    forall w, oz (D w) <= k*NT w.
  exists (DG y); split; first exact (norm_class_one_differential dg ay).
  move=> w; exact (norm_operator_least (op (DG y w))
    (mulr_ge0 kn (inner_norm_nonnegative hA _)) (@der y ay w)).
have le := @norm_differential_convex_bound R T ZV NT oz GT gz A A G k convex kn bd u a au aa.
have cost := le_trans (norm_operator_bound (op (G u-G a)) v)
  (ler_wpM2r (inner_norm_nonnegative hZ _) (le_trans le small)).
rewrite (linB (hom_eval_linear _)) div1r mulrC in cost.
have id : adj (G u) (G u v) = v.
  by apply: (inner_vectors_ext hZ)=> y; rewrite euclidean_rectangular_adjoint_pairing (@iso _ au).
have tri := inner_norm_triangle hB (G u v-G a v) (G a v-G a t).
rewrite addrA subrK in tri.
apply: (le_trans tri).
by rewrite -(linB (hom_linear _)) (aer_failure_split_length aa)
  (aer_failure_split_length au) id lerD2r.
Qed.
End FailureSplitGauge.
