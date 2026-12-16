(** OpenAI (2026), Lemma 8.1. Changes of parameters at the centres of the covering balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP RealNormUP Hom Bilinear NormRegularity NormDifferentialUP
  NormClassOneUP NormCoordinateSystemUP.
From Federer Require Import NormDifferentialLinear NormRegularityOperations
  NormDifferentialChain NormDifferentialLocal NormDifferentialArithmetic
  NormClassOneLaws NormClassZeroComposition NormOpenDomainLaws.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardAffine.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Variable z : X.
Variables (P G : Hom X X).


(** Source for [aer_inward_change]: blueprint eq:in:localscalar,
    eq:in:bulksigned and st:centre. At each centre of the cover,
    the parameter change and its inverse distort distances by
    a factor of at most six fifths. *)
Record aer_inward_change := {
  aer_inward_cancel : cancel P G;
  aer_inward_inverse_cancel : cancel G P;
  aer_inward_stretch : forall v, NX (P v) <= (6/5)*NX v;
  aer_inward_inverse_stretch : forall v, NX (G v) <= (6/5)*NX v
}.

(** Source for [aer_inward_affine]: blueprint st:centre.
    The input is in the coordinates at z. *)
Definition aer_inward_affine (x : X) := P x + z.

(** Source for [aer_inward_inverse]: blueprint st:centre.
    The input is in the coordinates at the original centre. *)
Definition aer_inward_inverse (x : X) := G x - G z.

Hypothesis change : aer_inward_change.
Local Notation T := aer_inward_affine.
Local Notation U := aer_inward_inverse.

(** Source for [aer_inward_affineK]: blueprint st:centre. *)
Lemma aer_inward_affineK : cancel T U.
Proof.
by move=> v; rewrite /aer_inward_inverse /aer_inward_affine (linD (hom_linear G)) addrK (aer_inward_cancel change).
Qed.

(** Source for [aer_inward_inverseK]: blueprint st:centre. *)
Lemma aer_inward_inverseK : cancel U T.
Proof.
by move=> v; rewrite /aer_inward_inverse /aer_inward_affine (linB (hom_linear P)) !(aer_inward_inverse_cancel change) subrK.
Qed.

(** Source for [aer_inward_affine_class]: blueprint st:centre.
    Use the affine class law on an arbitrary open domain. *)
Lemma aer_inward_affine_class (L : Hom X X) (b : X) (D : set X) (k : nat) :
  (forall v, NX (L v) <= (6/5)*NX v) ->
  (forall x, D x -> norm_domain_interior NX D x) ->
  norm_class gx gx D (fun x => L x + b) k.
Proof.
move=> high inside.
have bd : norm_bounded_linear NX NX L by exists (6/5); split=> //; lra.
exact (norm_class_add (norm_class_linear gx gx k inside bd)
  (norm_class_constant gx gx b k inside)).
Qed.

(** Source for [aer_inward_affine_differential]: blueprint st:centre.
    The linear part stays the same throughout the domain. *)
Lemma aer_inward_affine_differential (L : Hom X X) (b x : X) :
  (forall v, NX (L v) <= (6/5)*NX v) ->
  has_norm_differential NX NX setT (fun y => L y + b) x L.
Proof.
move=> high.
have bd : norm_bounded_linear NX NX L by exists (6/5); split=> //; lra.
have inside : norm_domain_interior NX setT x by exists 1; split=> //.
have eqn := norm_differential_add gx (norm_differential_linear gx gx inside bd)
  (norm_differential_constant gx gx b inside).
by rewrite addr0 in eqn.
Qed.

Variables (A : set X) (psi : X -> Y).
Local Notation D := (T @^-1` A).

(** Source for [aer_inward_preimage_class]: blueprint st:centre.
    This also applies to a normal frame along the original chart. *)
Lemma aer_inward_preimage_class k :
  norm_class gx gy A psi k -> norm_class gx gy D (fun x => psi (T x)) k.
Proof.
move=> smooth.
have inside x (_ : @setT X x) : norm_domain_interior NX setT x by exists 1; split=> //.
have st := @aer_inward_affine_class P z _ k (aer_inward_stretch change) inside.
have need := norm_class_zero_preimage_interior (norm_class_continuous st)
  (norm_class_continuous smooth).
exact (norm_class_compose_on (A:=D) (B:=A) (f:=T) (fun _ hx => hx)
  (@aer_inward_affine_class P z _ k (aer_inward_stretch change) need) smooth).
Qed.

(** Source for [aer_inward_preimage_differential]: blueprint st:centre.
    Compose the derivative with the same linear map at each point. *)
Lemma aer_inward_preimage_differential x L :
  has_norm_differential NX NY A psi (T x) L ->
  has_norm_differential NX NY D (fun y => psi (T y)) x (hom_comp L P).
Proof.
move=> diff.
have dt := @aer_inward_affine_differential P z x (aer_inward_stretch change).
have d := norm_differential_chain gx gx gy dt diff.
have inside : norm_domain_interior NX D x.
  have [r [rp ball]] := norm_differential_interior d.
  exists r; split=> // u hu; exact (ball _ hu).2.
exact (norm_differential_restrict (fun _ hx => conj I hx) inside d).
Qed.

Variables (W : set Y) (phi : Y -> X).

(** Source for [aer_inward_forward_class]: blueprint st:centre.
    The ambient coordinate neighbourhood stays the same. *)
Lemma aer_inward_forward_class k :
  norm_class gy gx W phi k -> norm_class gy gx W (fun y => U (phi y)) k.
Proof.
move=> cf.
have it x (_ : @setT X x) : norm_domain_interior NX setT x by exists 1; split=> //.
exact (norm_class_compose_on (fun _ _ => I) cf
  (@aer_inward_affine_class G (-(G z)) _ k (aer_inward_inverse_stretch change) it)).
Qed.

(** Source for [aer_inward_forward_differential]: blueprint st:centre. *)
Lemma aer_inward_forward_differential y L :
  has_norm_differential NY NX W phi y L ->
  has_norm_differential NY NX W (fun x => U (phi x)) y (hom_comp G L).
Proof.
move=> diff.
have du := @aer_inward_affine_differential G (-(G z)) (phi y) (aer_inward_inverse_stretch change).
have d := norm_differential_chain gy gx gx diff du.
exact (norm_differential_restrict (fun _ hy => conj hy I) (norm_differential_interior diff) d).
Qed.

(** Source for [aer_inward_coordinate_system]: blueprint st:centre,
    eq:in:bulksigned. Use the complete inverse image of the
    parameter domain. *)
Theorem aer_inward_coordinate_system (S : set Y) k :
  is_norm_coordinate_system gy gx S W A phi psi k ->
  is_norm_coordinate_system gy gx S W D (fun y => U (phi y)) (fun x => psi (T x)) k.
Proof.
move=> chart; constructor.
- exact (aer_inward_forward_class (norm_coordinate_class_forward chart)).
- exact (aer_inward_preimage_class (norm_coordinate_class_backward chart)).
- move=> y wy; rewrite /preimage /= aer_inward_inverseK.
  exact (norm_coordinate_forward_range chart wy).
- rewrite -(norm_coordinate_image chart); apply/seteqP; split.
  + by move=> _ [x dx <-]; exists (T x).
  move=> _ [x ax <-]; exists (U x).
  + by rewrite /preimage /= aer_inward_inverseK.
  by rewrite aer_inward_inverseK.
by move=> x dx; rewrite (norm_coordinate_cancel chart dx) aer_inward_affineK.
Qed.
End InwardAffine.
