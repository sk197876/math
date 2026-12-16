(** OpenAI (2026), Lemmas 2.5 and 2.7. Translation and
    change of unit in the base. See blueprint st:scaling. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP RealNormUP Hom NormRegularity NormDifferentialUP
  NormClassOneUP NormCoordinateSystemUP.
From Federer Require Import NormAffineDilationDifferentials NormRegularityOperations
  NormDifferentialChain NormDifferentialLocal NormDifferentialArithmetic
  NormClassOneLaws NormClassZeroComposition NormOpenDomainLaws.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BaseDilation.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Variables (a : X) (s : R).
Local Notation idX := (hom_of_linear (linear_id X)).

(** Source for [aer_base_dilation]: blueprint st:scaling.
    The input is measured in units of s about a. *)
Definition aer_base_dilation (x : X) := s*:x+a.

(** Source for [aer_base_inverse]: blueprint st:scaling.
    The input is in the original coordinates. *)
Definition aer_base_inverse (x : X) := s^-1*:x+ -(s^-1*:a).

(** Source for [aer_base_dilationK]: blueprint st:scaling. *)
Lemma aer_base_dilationK : 0 < s -> cancel aer_base_dilation aer_base_inverse.
Proof.
move=> sp x; by rewrite /aer_base_inverse /aer_base_dilation scalerDr addrK
  scalerA mulVf ?gt_eqF // scale1r.
Qed.

(** Source for [aer_base_inverseK]: blueprint st:scaling. *)
Lemma aer_base_inverseK : 0 < s -> cancel aer_base_inverse aer_base_dilation.
Proof.
move=> sp x; by rewrite /aer_base_inverse /aer_base_dilation scalerDr scalerN
  !scalerA mulfV ?gt_eqF // !scale1r subrK.
Qed.

(** Source for [aer_dilation_class]: blueprint st:scaling.
    Apply the class laws on any open domain. *)
Lemma aer_dilation_class (B : set X) (k : nat) (y : X) (r : R) :
  (forall x, B x -> norm_domain_interior NX B x) ->
  norm_class gx gx B (fun x => r*:x+y) k.
Proof.
move=> ib.
have h : norm_bounded_linear NX NX idX.
  by exists 1; split; [exact: ler01|move=> v; rewrite mul1r].
have cl := norm_class_linear gx gx k ib h.
exact (norm_class_add (norm_class_scale r cl) (norm_class_constant gx gx y k ib)).
Qed.

Variables (A : set X) (f : X -> Y).
Local Notation T := aer_base_dilation.
Local Notation B := (T @^-1` A).

(** Source for [aer_base_preimage_class]: blueprint st:scaling,
    change of units. Retain the full inverse image of the
    parameter domain. *)
Lemma aer_base_preimage_class (k : nat) :
  norm_class gx gy A f k -> norm_class gx gy B (fun x => f (T x)) k.
Proof.
move=> cf.
have it x (_ : @setT X x) : norm_domain_interior NX setT x by exists 1; split=> //.
have ct := aer_dilation_class k a s it.
have ob := norm_class_zero_preimage_interior (norm_class_continuous ct)
  (norm_class_continuous cf).
exact (norm_class_compose_on (A:=B) (B:=A) (f:=T) (fun _ hx => hx)
  (aer_dilation_class k a s ob) cf).
Qed.

(** Source for [aer_base_preimage_differential]: blueprint
    eq:st:scaled-volume. The differential acquires the factor s. *)
Lemma aer_base_preimage_differential (x : X) (L : Hom X Y) :
  has_norm_differential NX NY A f (T x) L ->
  has_norm_differential NX NY B (fun z => f (T z)) x (s*:L).
Proof.
move=> df.
have dt := norm_affine_dilation_differential gx s a x.
have d := norm_differential_chain gx gx gy dt df.
have eq : hom_comp L (s*:idX) = s*:L.
  apply: hom_ext=> v.
  by rewrite hom_compE !hom_scaleE -!hom_as_linearE linearZ.
rewrite eq in d.
have ib : norm_domain_interior NX B x.
  have [r [rp ball]] := norm_differential_interior d.
  exists r; split=> // v hv; exact (ball _ hv).2.
exact (norm_differential_restrict (fun _ hx => conj I hx) ib d).
Qed.
Variables (W : set Y) (phi : Y -> X).

(** Source for [aer_base_inverse_class]: blueprint st:scaling.
    Express the inverse chart in units of s about a. *)
Lemma aer_base_inverse_class (k : nat) :
  norm_class gy gx W phi k ->
  norm_class gy gx W (fun y => aer_base_inverse (phi y)) k.
Proof.
move=> cf.
have it x (_ : @setT X x) : norm_domain_interior NX setT x by exists 1; split=> //.
exact (norm_class_compose_on (fun _ _ => I) cf
  (aer_dilation_class k (-(s^-1*:a)) s^-1 it)).
Qed.

(** Source for [aer_base_inverse_differential]: blueprint
    st:scaling. The inverse differential acquires the factor
    reciprocal to s. *)
Lemma aer_base_inverse_differential (y : Y) (L : Hom Y X) :
  has_norm_differential NY NX W phi y L ->
  has_norm_differential NY NX W (fun z => aer_base_inverse (phi z)) y (s^-1*:L).
Proof.
move=> df.
have dt := norm_affine_dilation_differential gx s^-1 (-(s^-1*:a)) (phi y).
have d := norm_differential_chain gy gx gx df dt.
have eq : hom_comp (s^-1*:idX) L = s^-1*:L.
  by apply: hom_ext=> v; rewrite hom_compE !hom_scaleE.
rewrite eq in d.
exact (norm_differential_restrict (fun _ hx => conj hx I) (norm_differential_interior df) d).
Qed.
(** Source for [aer_base_coordinate_system]: blueprint
    st:scaling. The change of parameters leaves the ambient
    neighbourhood unchanged. *)
Theorem aer_base_coordinate_system (S : set Y) (k : nat) :
  0 < s -> is_norm_coordinate_system gy gx S W A phi f k ->
  is_norm_coordinate_system gy gx S W B
    (fun y => aer_base_inverse (phi y)) (fun x => f (T x)) k.
Proof.
move=> sp chart; constructor.
- exact (aer_base_inverse_class (norm_coordinate_class_forward chart)).
- exact (aer_base_preimage_class (norm_coordinate_class_backward chart)).
- move=> y wy; rewrite /preimage /= (aer_base_inverseK sp).
  exact (norm_coordinate_forward_range chart wy).
- rewrite -(norm_coordinate_image chart); apply/seteqP; split.
  + by move=> _ [x bx <-]; exists (T x).
  move=> _ [x ax <-]; exists (aer_base_inverse x).
  + by rewrite /preimage /= (aer_base_inverseK sp).
  by rewrite (aer_base_inverseK sp).
by move=> x bx; rewrite (norm_coordinate_cancel chart bx) (aer_base_dilationK sp).
Qed.
End BaseDilation.
