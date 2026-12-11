(** Federer (1969), 4.1.31, p.390:
    the printed planar current has boundary
    zero. Its product-boundary identity reduces
    this to the preceding actual boundary-square law. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import Hom Bilinear RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentBoundary CurrentBoundarySquared
  PlanarNonflatGeometry PlanarNonflatCurrentUP PlanarNonflatProductFormula.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

(** Source for [planar_nonflat_current_boundary_zero]:
    the boundary assertion in the original
    example, for every independent candidate.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_current_boundary_zero (R : realType) (h2 : (1+1:R)!=0)
    (T : @current_space R h2 2%N (fun _=>True) (@planar_nonflat_domain_open R) 1%N)
    (hT : @is_planar_nonflat_current R h2 T) :
  @current_boundary R h2 2%N 0%N (fun _=>True) (@planar_nonflat_domain_open R) T=0.
Proof.
rewrite (@planar_nonflat_current_product_boundary R h2 T hT) linearN.
apply/eqP; rewrite oppr_eq0; apply/eqP.
exact: (@current_boundary_squared R h2 2%N 0%N (fun _=>True) (@planar_nonflat_domain_open R) _).
Qed.
