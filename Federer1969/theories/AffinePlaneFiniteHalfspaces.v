(** Federer (1969), 4.1.32, p. 393: restriction
    to a containing affine plane is a
    finite succession of the printed closed-side
    restrictions. The original affine section gives
    the plane as the zero set of
    its affine residual; coordinate equalities give
    two closed sides each.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import Hom AffineMaps AffineSubspaceSpace GrassmannAbbreviations
  GrassmannSubspaces FiniteCoordinates EuclideanInnerProduct EuclideanScalarCoordinateMaps
  AffinePlaneLipschitzSection PolyhedralFiniteHalfspaces.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [affine_plane_finite_halfspaces]:
    every original affine plane has an exact
    finite closed-halfspace presentation, supporting the
    final common-plane grouping in 4.1.32,
    p. 393. Zero coordinate covectors,
    whole-space planes and zero ambient dimension
    are included; no compactness of the plane
    is asserted. *)
Theorem affine_plane_finite_halfspaces (R:realType) n d
    (A:set (R_n R n)):
  @is_affine_subspace_dim R (R_n R n) d A->
  exists q (a:'I_q->Hom (R_n R n) R^o) (c:'I_q->R),
    A=@polyhedral_finite_halfspaces R n q a c.
Proof.
move=>hA.
have[f [g [hF [hG [hCancel hRange]]]]]:=
  @affine_plane_lipschitz_section_exists R n d A hA.
pose X:=R_n R n.
pose residual:=fun x:X=>x-f (g x).
have hResidual:is_affine_map residual.
  move=>x y a b hab;rewrite /residual (hG x y a b hab) (hF _ _ a b hab).
  by rewrite !scalerBr opprD addrACA.
pose L:=@HomMap R X X (affine_linear_part residual)
  (introT (asboolP _) (@affine_linear_part_linear R X X residual hResidual)).
pose z:=-residual 0.
have hCarrier x:A x<->L x=z.
  split.
  - move=>hx;have[t ht]:=(hRange x).2 hx.
    have hZero:residual x=0 by rewrite -ht /residual hCancel subrr.
    change (residual x-residual 0= -residual 0).
    by rewrite hZero sub0r.
  - move=>hL;have hZero:residual x=0.
      rewrite (affine_decomposition residual x).
      change (residual 0+L x=0);by rewrite hL /z addrN.
    have hFixed:x=f (g x) by apply/eqP;rewrite -subr_eq0;apply/eqP; exact hZero.
    apply:(hRange x).1;exists (g x);exact:esym hFixed.
pose I:finType:=[the finType of ('I_n*bool)%type].
pose a0 (i:I):Hom X R^o:=if i.2
  then hom_comp (@euclidean_scalar_coordinate_map R n i.1) L
  else -(hom_comp (@euclidean_scalar_coordinate_map R n i.1) L).
pose c0 (i:I):R:=if i.2 then z i.1 else -z i.1.
have hSides x:A x<->forall i:I,a0 i x<=c0 i.
  rewrite hCarrier;split.
  - move=>hx [i b];case:b.
    + change (is_true ((L x) i<=z i));by rewrite hx.
    + change (is_true (-(L x) i<= -z i));by rewrite hx.
  - move=>hx;apply/ffunP=>i;apply/eqP;rewrite eq_le;apply/andP;split.
    + exact:hx (i,true).
    + have h:=hx (i,false).
      change (is_true (-(L x) i<= -z i)) in h.
      by rewrite lerN2 in h.
pose a:=fun i:'I_#|I|=>a0 (enum_val i).
pose c:=fun i:'I_#|I|=>c0 (enum_val i).
exists #|I|,a,c;apply/seteqP;split=>x hx.
- move=>i;exact:(hSides x).1 hx (enum_val i).
- apply:(hSides x).2=>i.
  have h:=hx (enum_rank i).
  by rewrite /a /c enum_rankK in h.
Qed.
