(** OpenAI (2026), proof of Proposition 4.3.
    A bound for the variation of the first differential. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP RealNormUP Hom Bilinear NormRegularity NormDifferentialUP
  NormClassOneUP NormDifferentialLocal NormDifferentialChain NormDifferentialLinear
  NormDifferentialDirectional NormDifferentialFiniteCalculus ProductInnerDifferential NormHigherDifferentialUP
  NormHigherDifferentialFields NormHigherDifferentialUnique NormCompactFunctionBound
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearZero
  ContinuousMultilinearNorm ContinuousMultilinearEvaluationBound
  ConcatenatedFamilies MultilinearArguments MultilinearSuccessorArguments
  NormMetric.
From Federer Require Import InnerConvex NormDifferentialConvexBound
  ContinuousMultilinearOne NormHigherDifferentialFirst NormOperatorNormUP.
From OpenAI2026aer Require Import InwardHigher.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ContactSlope.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY gx gy).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY gx gy).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY gx gy).
Local Notation law := (fun j => @ContinuousMultilinear.laws R j X Y NX NY gx gy).
Local Notation HD := (@has_norm_higher_differential R X Y NX Z ev ZN).
Local Notation c := (6/5:R).
Variables (A : set X) (f : X -> Y).


Variables (j : nat) (k : R) (M : X -> Hom X Y).
Local Notation cls := (@aer_inward_derivatives R X Y NX NY gx gy).
Local Notation op := (continuous_multilinear_one_operator (law 1%N)).
Local Notation W := (Z 1%N).
Local Notation NW := (ZN 1%N).
Hypotheses (jp : (2 <= j)%N) (kn : 0 <= k) (convex : is_inner_convex A)
  (reg : norm_class gx gy A f j) (high : cls A f j k)
  (dm : forall z, A z -> has_norm_differential NX NY A f z (M z)).

(** Source for [aer_contact_slope]: blueprint
    eq:sx:signed:derivatives and eq:st:centre. Apply the
    convex-domain estimate to the field of one-linear maps.
    The norm of its differential is bounded by the norm of
    the second differential. *)
Theorem aer_contact_slope (x y : X) :
    A x -> A y -> forall u, NY (M x u-M y u) <= k*NX (x-y)*NX u.
Proof.
move=> ax ay u.
have [_ [F [df _]]] := norm_class_lower jp reg.
have [D dd] := norm_higher_differential_field_previous gx gy law df.
have bd z (az : A z) : exists L : Hom X W, has_norm_differential NX NW A D z L /\
    forall v, NW (L v) <= k*NX v.
  have [L [dl vl]] := norm_higher_differential_field_step_elim gx dd (df _ az).
  exists L; split=> // v.
  apply: (multilinear_operator_least (continuous_multilinear_norm_laws (law 1%N) (L v))).
  - exact (mulr_ge0 kn (real_seminorm_nonnegative gx.1 _)).
  move=> t; rewrite (vl t v).
  apply: (le_trans (multilinear_operator_bound
    (continuous_multilinear_norm_laws (law 2%N) (F z)) _)).
  rewrite /multilinear_successor_arguments multilinear_arguments_cast_product
    multilinear_arguments_product !big_ord1 ffunE [NX (t ord0)*_]mulrC mulrA.
  have cap := @high 2%N (introT andP (conj (leqnn 2) jp)) z (F z) (df _ az).
  rewrite /= expr1 in cap.
  apply: (ler_wpM2r (real_seminorm_nonnegative gx.1 _)).
  exact (ler_wpM2r (real_seminorm_nonnegative gx.1 _) cap).
have gw := continuous_multilinear_norm_is_norm gy (law 1%N).
have cost := @norm_differential_convex_bound R X W NX NW gx gw A A D k convex kn bd x y ax ay.
have same z (az : A z) : M z = op (D z).
  apply: (norm_differential_unique gx gy (@dm _ az)).
  exact ((@norm_higher_differential_first R X Y NX NY gx gy Z ev ZN law A f z (D z)).1
    (dd _ az)).
rewrite (same x ax) (same y ay).
change (is_true (NY (ev 1%N [ffun _ => u] (D x)-ev 1%N [ffun _ => u] (D y))
  <= k*NX (x-y)*NX u)).
rewrite -(linB (hom_linear _)).
apply: (le_trans (norm_operator_bound (continuous_multilinear_one_norm_laws
  (law 1%N) (D x-D y)) u)).
exact (ler_wpM2r (real_seminorm_nonnegative gx.1 _) cost).
Qed.
End ContactSlope.
