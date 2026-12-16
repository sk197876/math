(** OpenAI (2026), proof of Proposition 4.3.
    Higher derivatives in the shifted charts. *)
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
From OpenAI2026aer Require Import InwardAffine InwardHigher.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ContactHigher.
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


(** Source for [aer_contact_higher_price]: blueprint
    eq:sx:signed:derivatives. The first differential is
    handled by the isometry at the centre. *)
Lemma aer_contact_higher_price (i : nat) (k : R) :
    (2 <= i)%N -> 0 <= k -> k^+i.-1 * c^+i <= (2*k)^+i.-1.
Proof.
move=> lo kn.
rewrite [(2*k)^+i.-1]exprMn [k^+i.-1 * c^+i]mulrC.
apply: (ler_wpM2r (exprn_ge0 _ kn)).
have cn : 0 <= c by lra.
case: i lo=> [//|[//|i]] _ /=.
rewrite [c^+i.+2]exprS [c^+i.+1]exprS mulrA [2^+i.+1]exprS.
apply: (ler_pM (mulr_ge0 cn cn) (exprn_ge0 _ cn)); first by lra.
by apply: (lerXn2r i cn (ler0n R 2)); lra.
Qed.

Variables (j : nat) (k : R) (z : X) (P : Hom X X) (B : set X).
Local Notation T := (aer_inward_affine z P).
Local Notation g := (fun x => f (T x)).
Local Notation cls := (@aer_inward_derivatives R X Y NX NY gx gy).
Hypotheses (kn : 0 <= k) (reg : norm_class gx gy A f j) (high : cls A f j k)
  (stretch : forall v, NX (P v) <= c*NX v)
  (into : forall x, B x -> A (T x)).

(** Source for [aer_contact_higher]: blueprint
    eq:sx:signed:derivatives. The common factor two suffices
    at every order, including for a vanishing curvature bound. *)
Theorem aer_contact_higher :
    norm_class gx gy B g j -> cls B g j (2*k).
Proof.
move=> smooth i /andP[lo ij] x d hd.
have [_ [F [df _]]] := norm_class_lower ij reg.
have [_ [G [dg _]]] := norm_class_lower ij smooth.
have bx : B x := norm_higher_differential_domain gx hd.
rewrite (norm_higher_differential_unique gx gy law hd (dg _ bx)).
have le := @aer_inward_higher_norm R X Y NX NY gx gy A f z P B stretch into
  i F G df dg x bx.
apply: (le_trans le); apply: (le_trans _ (aer_contact_higher_price lo kn)).
have cn : 0 <= c by lra.
apply: (ler_wpM2r (exprn_ge0 _ cn)).
exact (@high i (introT andP (conj lo ij)) _ _ (df _ (@into x bx))).
Qed.
End ContactHigher.
