(** OpenAI (2026), proof of Proposition 4.3.
    Variation of the height coordinates. *)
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
From Federer Require Import EuclideanRectangularAdjoint CoareaAdjointBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ContactDual.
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

(** Source for [aer_contact_dual_contraction]: blueprint
    eq:st:gauge and lt:config. The adjoint of the normal
    isometry is a contraction. *)
Lemma aer_contact_dual_contraction (F : ZV) :
    (forall v w, B (F v) (F w) = BZ v w) -> forall x, NZ (adj F x) <= N x.
Proof.
move=> iso x.
have bd v : N (F v) <= 1 * NZ v.
  rewrite mul1r -(ler_sqr (inner_norm_nonnegative hB _) (inner_norm_nonnegative hZ _)).
  by rewrite !inner_norm_sqr iso.
by have := @euclidean_rectangular_adjoint_bound R j n F 1 ler01 bd x; rewrite mul1r.
Qed.

Variables (A : set Y) (k : R) (G : T -> ZV) (DG : T -> Hom T ZV).
Hypotheses (kn : 0 <= k) (convex : is_inner_convex A)
  (dg : is_norm_class_one_field NT oz A G DG)
  (der : forall y, A y -> forall u v, N (DG y u v) <= k*NT u*NZ v).

(** Source for [aer_contact_dual_variation]: blueprint
    eq:st:frame-class and lt:config. Pass the convex
    variation estimate to the adjoint. *)
Lemma aer_contact_dual_variation (u v : T) :
    A u -> A v -> forall x, NZ (adj (G u) x-adj (G v) x) <= k*NT (u-v)*N x.
Proof.
move=> au av x.
have bd y (ay : A y) : exists D : Hom T ZV, has_norm_differential NT oz A G y D /\
    forall w, oz (D w) <= k*NT w.
  exists (DG y); split; first exact (norm_class_one_differential dg ay).
  move=> w; exact (norm_operator_least (op (DG y w))
    (mulr_ge0 kn (inner_norm_nonnegative hA _)) (@der y ay w)).
have le := @norm_differential_convex_bound R T ZV NT oz GT gz A A G k convex kn bd u v au av.
have cost w := le_trans (norm_operator_bound (op (G u-G v)) w)
  (ler_wpM2r (inner_norm_nonnegative hZ _) le).
have dual := @euclidean_rectangular_adjoint_bound R j n (G u-G v) _
  (mulr_ge0 kn (inner_norm_nonnegative hA _)) cost x.
by rewrite (linB (@euclidean_rectangular_adjoint_linear R j n))
  (linB (hom_eval_linear _)) in dual.
Qed.

Hypothesis iso : forall y, A y -> forall v w, B (G y v) (G y w) = BZ v w.

(** Source for [aer_contact_dual_height]: blueprint
    eq:st:gauge and lt:config. Evaluate the difference of
    the two coordinate maps on the shorter, known height.
    Bound the remaining term by contraction. *)
Theorem aer_contact_dual_height (u v : T) (x z p q : V) :
    A u -> A v -> k*N (x-p) <= 1/16 ->
    NT (v-u) <= 32*N (x-z) -> N (q-p) <= 2*NT (v-u) ->
    NZ (adj (G u) (x-p)-adj (G v) (z-q)) <= 100*N (x-z).
Proof.
move=> au av small base chord.
have first := aer_contact_dual_variation au av (x-p).
rewrite -[u-v]opprB inner_normN mulrAC in first.
have hi := le_trans first (ler_wpM2r (inner_norm_nonnegative hA _) small).
have tri := inner_norm_triangle hB (x-z) (q-p).
have e : x-p-(z-q) = (x-z)+(q-p).
  by rewrite opprD addrACA opprK [-p+q]addrC.
rewrite -e in tri.
have lo := le_trans (aer_contact_dual_contraction (@iso v av) _) tri.
rewrite (linB (hom_linear _)) in lo.
have both := inner_norm_triangle hZ (adj (G u) (x-p)-adj (G v) (x-p))
  (adj (G v) (x-p)-adj (G v) (z-q)).
rewrite addrA subrK in both.
have nn := inner_norm_nonnegative hB (x-z).
by lra.
Qed.
End ContactDual.
