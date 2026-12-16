(** OpenAI (2026), Lemma 8.1. The normal connection after rotation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormRegularity
  NormDifferentialUP NormClassOneUP NormDifferentialDirectional
  NormOperatorNormUP NormRegularityDerivativeField NormClassOneLocalLipschitz
  ContinuousMultilinearUP ContinuousMultilinearNorm ContinuousMultilinearOne
  ContinuousMultilinearSealed.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness FiniteCoordinates EuclideanHomOperator EuclideanAdjoint
  AdjointLaws AlgebraUP EuclideanEndomorphismAlgebra EuclideanEndomorphismExponential.
From Federer Require Import NormDifferentialBilinearProduct NormDifferentialLocal
  NormDifferentialLinear NormBilinearDifferentialAlgebra NormBoundedBilinearUP
  EuclideanRectangularAdjoint CoareaAdjointBound InnerCauchy InnerNormInequalities
  InnerProductUP InnerProductLaws ContinuousOperatorUP.
From Federer Require Import NormDifferentialChain NormRegularityOperations
  NormRegularityBilinear NormClassOneLaws NormClassZeroComposition NormOpenDomainLaws
  TraceCyclic.
From OpenAI2026aer Require Import OperatorCalculus InwardGaugeLipschitz
  InwardGaugeExponential InwardGaugeSkew InwardGaugeRotation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardGaugeConnection.
Variables (R : realType) (m n j : nat).
Local Notation T := (R_n R m).
Local Notation V := (R_n R n).
Local Notation Z := (R_n R j).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R j).
Local Notation B := (@euclidean_inner_product R n).
Local Notation BZ := (@euclidean_inner_product R j).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation NZ := (inner_norm hZ).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation GZ := (inner_norm_real_norm hZ).
Local Notation H := (Hom Z Z).
Local Notation ZV := (Hom Z V).
Local Notation O := (@euclidean_operator_norm R j j).
Local Notation G := (@euclidean_operator_norm_is_norm R j j).
Local Notation oz := (@euclidean_operator_norm R j n).
Local Notation gz := (@euclidean_operator_norm_is_norm R j n).
Local Notation op := (continuous_operator_norm_laws (@euclidean_hom_operator_space R j n)).
Local Notation opp := (continuous_operator_norm_laws (@euclidean_hom_operator_space R j j)).
Local Notation adj := (@euclidean_rectangular_adjoint R j n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation Id := (hom_of_linear (linear_id Z)).
Variables (A : set T) (F : T -> ZV) (D : T -> Hom T ZV)
  (E : H -> H) (DE : H -> Hom H H) (M : Hom T H) (U a L : R).
Hypotheses (exponential : aer_inward_exponential E DE U a)
  (skew : forall u, aer_inward_skew (M u)).
Local Notation rot x := (E (M x)).
Local Notation drot x := (hom_comp (DE (M x)) M).
Local Notation Y := (fun x => hom_comp (F x) (E (M x))).
Hypotheses (orth : forall x, A x -> forall v w, B (F x v) (F x w) = BZ v w)
  (zero : A 0) (neg : forall u v, M u v = -adj (F 0) (D 0 u v)).


(** Source for [aer_inward_rotated_contraction]: blueprint eq:st:gauge.
    The adjoint of the rotation acts isometrically on the normal
    coordinates. Only the upper bound is needed. *)
Lemma aer_inward_rotated_contraction x (w : V) :
  NZ (adj (Y x) w) <= NZ (adj (F x) w).
Proof.
have eqn : adj (Y x) w = euclidean_rectangular_adjoint (rot x) (adj (F x) w).
  apply: (inner_vectors_ext hZ)=> v.
  by rewrite !euclidean_rectangular_adjoint_pairing hom_compE.
have high v : NZ (rot x v) <= 1 * NZ v.
  have len : NZ v = NZ (rot x v).
    apply: inner_norm_value; first exact: inner_norm_nonnegative.
    by rewrite inner_norm_sqr (exponential.2.2.1 _ (skew x)).1.
  by rewrite mul1r len.
rewrite eqn.
by have := @euclidean_rectangular_adjoint_bound R j j (rot x) 1 ler01 high (adj (F x) w);
  rewrite mul1r.
Qed.

(** Source for [aer_inward_connection_identity]: blueprint eq:st:gauge-bound.
    Subtract the connection at the new centre. The two constant
    terms cancel by the choice of the infinitesimal rotation. *)
Lemma aer_inward_connection_identity x (u : T) (v w q : Z) :
  A x ->
  adj (F x) (D x u w + F x q) =
    adj (F x) ((D x u-D 0 u) w) + adj (F x-F 0) (D 0 u w) +
      (-(M u (w-v)) + (q-M u v)).
Proof.
move=> ax.
have inv : adj (F x) (F x q) = q.
  by apply: (inner_vectors_ext hZ)=> y; rewrite euclidean_rectangular_adjoint_pairing (@orth x ax).
rewrite (linD (hom_linear _)) inv (linB (@euclidean_rectangular_adjoint_linear R j n))
  !(linB (hom_eval_linear _)) !(linB (hom_linear _)).
rewrite opprB [q-M u v]addrC [M u v-_+_]addrACA subrr add0r neg opprK.
by rewrite !addrA !subrK.
Qed.

Hypotheses (lop : 1 <= L) (bound : forall u, O (M u) <= L * NT u)
  (near : forall x, A x -> O (M x) < a).

(** Source for [aer_inward_rotation_bounds]: blueprint eq:st:gauge-bound.
    Apply the local Lipschitz bounds for the exponential and its
    differential on the same neighbourhood. *)
Lemma aer_inward_rotation_bounds x u v : A x ->
  [ /\ NZ (rot x v) = NZ v,
    NZ (rot x v - v) <= U * L * NT x * NZ v,
    NZ (drot x u v) <= U * L * NT u * NZ v &
    NZ (drot x u v - M u v) <= U * L^+2 * NT x * NT u * NZ v ].
Proof.
move=> ax.
have up := le_trans ler01 exponential.2.2.2.1.
have [delta ddelta] := exponential.2.2.2.2.2 _ (@near x ax).
have [size lip] := ddelta (M u).
have vn := inner_norm_nonnegative hZ v.
split.
- apply: inner_norm_value; first exact: inner_norm_nonnegative.
  by rewrite inner_norm_sqr (exponential.2.2.1 _ (skew x)).1.
- have est := norm_operator_bound (opp (rot x-Id)) v.
  rewrite (linB (hom_eval_linear _)) hom_of_linearE in est.
  rewrite -[U*L*_]mulrA.
  exact (le_trans est (ler_wpM2r vn (le_trans delta (ler_wpM2l up (bound x))))).
- rewrite hom_compE -[U*L*_]mulrA.
  exact (le_trans (norm_operator_bound (opp _) v)
    (ler_wpM2r vn (le_trans size (ler_wpM2l up (bound u))))).
have delta2 := le_trans lip (ler_pM (mulr_ge0 up (norm_operator_nonnegative (opp _)))
  (norm_operator_nonnegative (opp _)) (ler_wpM2l up (bound x)) (bound u)).
have est := norm_operator_bound (opp (DE (M x) (M u)-M u)) v.
rewrite (linB (hom_eval_linear _)) in est.
rewrite hom_compE.
have eqn : U*L^+2*NT x*NT u = U*(L*NT x)*(L*NT u) by ring.
rewrite eqn.
exact (le_trans est (ler_wpM2r vn delta2)).
Qed.

Hypotheses (high : forall x, A x -> forall u, oz (D x u) <= L * NT u)
  (close : forall x, A x -> oz (F x - F 0) <= L * NT x /\
    forall u, oz (D x u-D 0 u) <= L * NT x * NT u).

(** Source for [aer_inward_rotated_bound]: blueprint eq:st:gauge-bound.
    Each term in the connection contains a difference between two
    values at a distance at most the norm of the new parameter. *)
Theorem aer_inward_rotated_bound x (u : T) (v : Z) :
  A x -> let y := D x u (rot x v) + F x (drot x u v) in
  N y <= (L+U*L) * NT u * NZ v /\
  NZ (adj (Y x) y) <= (L+L^+2+2*U*L^+2) * NT x * NT u * NZ v.
Proof.
move=> ax y.
have [length small size delta] := @aer_inward_rotation_bounds x u v ax.
have [change lip] := @close x ax.
have vn := inner_norm_nonnegative hZ v.
have xn := inner_norm_nonnegative hA x.
have un := inner_norm_nonnegative hA u.
have lp := le_trans ler01 lop.
have frame := @aer_inward_frame_length R m n j A F orth x ax.
have trans := @aer_inward_frame_transpose R m n j A F orth x ax.
have est (P : ZV) c (upper : oz P <= c) : N (P (rot x v)) <= c * NZ v.
  have aux := norm_operator_bound (op P) (rot x v).
  rewrite length in aux.
  exact (le_trans aux (ler_wpM2r vn upper)).
split.
- rewrite /y; apply: (le_trans (inner_norm_triangle hB _ _)).
  rewrite frame !mulrDl.
  exact (lerD (est _ _ (@high x ax u)) size).
apply: (le_trans (aer_inward_rotated_contraction x y)).
rewrite /y (@aer_inward_connection_identity x u v _ _ ax).
have e1 := le_trans (trans _) (est _ _ (lip u)).
have e2 := @euclidean_rectangular_adjoint_bound R j n (F x-F 0) (L*NT x)
  (mulr_ge0 lp xn) (fun w => le_trans (norm_operator_bound (op _) w)
    (ler_wpM2r (inner_norm_nonnegative hZ w) change)) (D 0 u (rot x v)).
have e3 := le_trans e2 (ler_wpM2l (mulr_ge0 lp xn) (est _ _ (@high 0 zero u))).
have e4 := le_trans (norm_operator_bound (opp (M u)) (rot x v-v))
  (ler_pM (norm_operator_nonnegative (opp _)) (inner_norm_nonnegative hZ _) (bound u) small).
have e5 := inner_norm_triangle hZ (-(M u (rot x v-v))) (drot x u v-M u v).
rewrite inner_normN in e5.
have e6 := le_trans e5 (lerD e4 delta).
have e7 := le_trans (inner_norm_triangle hZ _ _) (lerD e1 e3).
apply: (le_trans (inner_norm_triangle hZ _ _)).
apply: (le_trans (lerD e7 e6)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End InwardGaugeConnection.
