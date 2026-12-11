(** Federer (1969), 4.1.32, p. 393: a
    bounded smooth approximation from the closed side
    of the halfspace gives the original measurable
    restriction on tests. Its independent scalar laws
    precede the existence witness. The original smooth
    unit cutoff is from 3.1.11, p. 223.
     *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import Hom RealNormUP NormRegularity InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [is_halfspace_cutoff_sequence]: smooth
    scalar multipliers in [0,1], equal to one
    on the original closed halfspace and eventually
    zero at each point outside it, supporting
    Federer 4.1.32, p. 393. The boundary
    value is exactly one; no null-boundary premise
    is imposed on the current. *)
Record is_halfspace_cutoff_sequence (R:realType) n
    (a:Hom (R_n R n) R^o) (c:R) (g:nat->R_n R n->R):Prop:={
  (** Source: the old scalar cutoff is smooth of
      every order, 3.1.11, p. 223, supporting
      the halfspace restriction in 4.1.32, p. 393. *)
  halfspace_cutoff_sequence_smooth:forall k,
    norm_class_all_orders (inner_norm_real_norm (@euclidean_inner_productP R n))
      (@scalar_absolute_value_norm R) (fun _=>True) (g k);
  (** Source: the old scalar cutoff has range
      [0,1], 3.1.11, p. 223, supporting
      bounded convergence for 4.1.32, p. 393. *)
  halfspace_cutoff_sequence_bounds:forall k x,0<=g k x<=1;
  (** Source: retain the closed-side characteristic
      value in the original restriction of 4.1.32,
      p. 393, using the cutoff plateau of
      3.1.11, p. 223. *)
  halfspace_cutoff_sequence_closed_side:forall k x,a x<=c->g k x = 1;
  (** Source: positive distance in the scalar
      inequality eventually reaches the old zero
      plateau of 3.1.11, p. 223, supporting
      4.1.32, p. 393. *)
  halfspace_cutoff_sequence_outside:forall x,c<a x->
    exists N,forall k,(N<=k)%N->g k x=0
}.
