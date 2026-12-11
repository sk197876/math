(** Federer (1969), 4.1.32, p. 393: the literal
    finite-inequality regions are convex, and their oriented
    affine-image currents are normal and have finite mass.
    These supporting laws prepare the original positive-cell
    mass decomposition without asserting its still separate
    common-refinement theorem.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import CurrentDensityUP
  Hom AffineMaps RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity InnerNorm InnerConvex HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanAffineSmooth
  SmoothCompactSet SmoothCompactImage CurrentSpaces CurrentMassSealed
  NormalCurrentsUP CompactRepresentedCurrentMass CurrentSupportGeometry
  CurrentPushforwardSupport CurrentCompactPushforwardAlgebra
  CurrentJoinAffineSourcePushforward PolyhedralConvexCellDefinitions
  PolyhedralNormal OrientedConvexCellsPolyhedral PolyhedralHalfspaceGeometry EuclideanRestrictedCompactSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [compact_polyhedral_region_convex]: a compact
    region defined by the original finite linear inequalities is
    convex, supporting the convex-cell definition of 4.1.32, p. 393.
    Zero covectors and the empty region are retained. *)
Theorem compact_polyhedral_region_convex (R:realType) m
    (W:set (R_n R m)):
  @is_compact_polyhedral_region R m W->is_inner_convex W.
Proof.
move=>[_ [q [a [c hDescription]]]] x y hx hy t ht0 ht1.
apply:(hDescription _).2=>i.
exact (@polyhedral_halfspace_convex R m (a i) (c i) x y
  ((hDescription x).1 hx i) ((hDescription y).1 hy i) t ht0 ht1).
Qed.

(** Source for [oriented_convex_cell_normal]: every literal
    oriented convex cell in the final decomposition is normal,
    supporting the exact original mass formula in Federer
    4.1.32, p. 393. This follows from the already proved
    integral polyhedral membership, not a new density assumption. *)
Theorem oriented_convex_cell_normal (R:realType) (h2:(1+1:R)!=0)
    n m (T:@full_current_space R h2 n m):
  @is_oriented_convex_cell R h2 n m T->
    @is_normal_current R h2 n (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) m T.
Proof.
move=>hCell;apply:integral_polyhedral_union_normal.
exact:oriented_convex_cell_integral_polyhedral hCell.
Qed.

(** Source for [oriented_convex_cell_finite_mass]: the masses in
    the finite-cell representation of Federer 4.1.32, p. 393,
    are finite for every original cell. Singular affine maps,
    empty regions and degree zero are included. *)
Theorem oriented_convex_cell_finite_mass (R:realType) (h2:(1+1:R)!=0)
    n m (T:@full_current_space R h2 n m):
  @is_oriented_convex_cell R h2 n m T->
    (@CurrentMass.value R h2 n m (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) T< +oo)%E.
Proof.
move=>hCell;have hNormal:=@oriented_convex_cell_normal R h2 n m T hCell.
exact:(@compact_represented_current_finite_mass R h2 n m (fun _=>True)
  (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
    (inner_norm (@euclidean_inner_productP R n)) x) T hNormal.1.1 hNormal.2).
Qed.
