(** Federer (1969), 4.1.32, p. 393: distinct
    containing planes of the same finite dimension
    cannot contain one another. Recenter both
    affine cosets at one common point and
    apply the original equal-dimension subspace
    inclusion law.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom ModuleQuotient AffineSubspaceSpace GrassmannAbbreviations
  GrassmannSubspaces GrassmannDimensionInclusion.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [affine_plane_equal_dimension_inclusion]:
    the geometric grouping step for the finite
    cell decomposition of 4.1.32, p. 393,
    by the earlier finite-dimensional linear algebra
    of 1.6.1–1.6.2, pp. 23–24. No
    ambient finite dimension is required. *)
Theorem affine_plane_equal_dimension_inclusion (R:realType) (X:lmodType R)
    m (A B:set X):
  @is_affine_subspace_dim R X m A->
  @is_affine_subspace_dim R X m B->A `<=` B->A=B.
Proof.
move=>[a [P ->]] [b [Q ->]] hIn.
have ha:affine_coset b Q a:=hIn a (affine_coset_base a P).
have hRecenter:affine_coset b Q=affine_coset a Q:=affine_coset_move ha.
rewrite hRecenter in hIn *.
have hPQ:forall w,grassmann_val P w->grassmann_val Q w.
  move=>w hw;have h:=hIn (a+w) (affine_coset_add a hw).
  change (grassmann_val Q (a+w-a)) in h.
  by move:h;rewrite addrC addKr.
apply/seteqP;split=>x hx.
- exact:hIn x hx.
- apply:(@grassmann_equal_dimension_inclusion R X m P Q hPQ (x-a)).2.
  exact:hx.
Qed.
