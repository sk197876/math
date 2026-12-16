(** OpenAI (2026), proof of Proposition 4.3.
    A projection estimate at a point of the support. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ContactNearest.
Variable R : realType.

(** Source for [aer_contact_nearest_scalar]: blueprint
    lt:config. The term from the normal height consumes
    at most half the lower bound for the squared chord. *)
Lemma aer_contact_nearest_scalar (d l p a b : R) :
    0 <= d -> 0 <= p -> d/2 <= l -> l <= 2*d ->
    a <= 1/16*d*d -> b <= p* l -> l^+2 <= 2*(a+b) ->
    d <= 32* p.
Proof.
move=> dn pn lower upper aa bb small.
case: (eqVneq d 0)=> [->|ne]; first exact (mulr_ge0 (ler0n R _) pn).
have dp : 0 < d by rewrite lt_def ne dn.
have low : 0 <= d/2 by exact (divr_ge0 dn (ler0n R 2)).
have lo := lerXn2r 2 low (le_trans low lower) lower.
have hi := le_trans bb (ler_wpM2l pn upper).
have e : (d/2)^+2 = (d*d)/4 by field.
have f : 1/16*d*d = (d*d)/16 by ring.
have g : p*(2*d) = 2*(p*d) by ring.
rewrite e in lo; rewrite f in aa; rewrite g in hi.
by rewrite -(ler_pM2r dp) -mulrA; lra.
Qed.

Variable n : nat.
Local Notation V := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation bi := (inner_bilinear hB).

(** Source for [aer_contact_nearest_chord]: blueprint
    lt:config and lt:new-nearest. Compare z with two
    points of the surface. The line segment between
    x and z need not lie in the tube. *)
Lemma aer_contact_nearest_chord (x z p q : V) :
    N (z-q) <= N (z-p) ->
    N (q-p)^+2 <= 2*(B (x-p) (q-p)+B (z-x) (q-p)).
Proof.
move=> near.
have sq := lerXn2r 2 (inner_norm_nonnegative hB _) (inner_norm_nonnegative hB _) near.
have ez : z-q = (z-p)-(q-p) by rewrite opprD addrACA addrN addr0.
have ex : z-p = (x-p)+(z-x) by rewrite [(x-p)+(z-x)]addrC addrA subrK.
rewrite ez !inner_norm_sqr (bilBl bi) (bilBr bi (z-p) (z-p) (q-p))
  (bilBr bi (q-p) (z-p) (q-p))
  (inner_symmetric hB (q-p) (z-p)) in sq.
by rewrite inner_norm_sqr -(bilDl bi) -ex; lra.
Qed.

(** Source for [aer_contact_nearest_position]: blueprint
    lt:config. Use the tangent map t at the projection
    p of x and the chord from p to the projection q of z. *)
Theorem aer_contact_nearest_position (x z p q t : V) (d k : R) :
    0 <= d -> k*N (x-p) <= 1/16 ->
    d/2 <= N (q-p) -> N (q-p) <= 2*d ->
    B (x-p) t <= 0 -> N (q-p-t) <= k*d*d ->
    N (z-q) <= N (z-p) -> d <= 32*N (x-z).
Proof.
move=> dn small lo hi normal rem near.
apply: (@aer_contact_nearest_scalar d (N (q-p)) (N (x-z))
  (B (x-p) (q-p)) (B (z-x) (q-p)) dn (inner_norm_nonnegative hB _) lo hi).
- have le := le_trans (inner_cauchy_upper hB (x-p) (q-p-t))
    (ler_wpM2l (inner_norm_nonnegative hB _) rem).
  have bd := ler_wpM2r dn (ler_wpM2r dn small).
  rewrite (bilBr bi) !mulrA [N (x-p)*k]mulrC in le.
  by lra.
- by rewrite -[x-z]opprB inner_normN; exact (inner_cauchy_upper hB _ _).
exact (@aer_contact_nearest_chord x z p q near).
Qed.
End ContactNearest.
