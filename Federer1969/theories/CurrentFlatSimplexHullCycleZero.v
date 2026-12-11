(** Federer (1969), 4.1.32, p. 392: the
    closed difference in the projective simplex proof
    is zero. Its support lies in the target
    vertex hull, whose affine dimension is at most
    the positive current degree. Separate strict and
    equal dimensions as in 4.1.15 and the preceding
    top-degree cone argument.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  AffineSubspaceSpace CurrentSpaces CurrentBoundary CurrentSupportGeometry
  FlatCurrentsUP PolyhedralCurrentGenerators SimplexHullAffinePlane
  CurrentFlatLipschitzSection CurrentFlatAffinePlaneSupport
  CurrentFlatAffineCycleZero.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_flat_simplex_hull_cycle_zero]:
    Q=0 from boundary Q=0 and support Q in
    the convex hull of m+1 points, exactly the
    closing step of the projective simplex proof in
    Federer 4.1.32, p. 392. The current degree
    is positive; no mass or normality is assumed. *)
Theorem current_flat_simplex_hull_cycle_zero (R:realType)
    (h2:(1+1:R)!=0) n j (v:'I_(j.+2)->R_n R n)
    (T:@current_space R h2 n (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) j.+1)
    (hFlat:@is_flat_current R h2 n j.+1 (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) T):
  @current_support R h2 n (fun _=>True)
    (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
      (inner_norm (@euclidean_inner_productP R n)) x) j.+1 T `<=`
    @polyhedral_simplex_vertex_hull R n j.+1 v->
  @current_boundary R h2 n j (fun _=>True)
    (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
      (inner_norm (@euclidean_inner_productP R n)) x) T=0->T=0.
Proof.
move=>hHull hClosed.
have[d [A [hd [hA hHullA]]]]:=@simplex_hull_affine_plane_exists R n j.+1 v.
have hSupport:=subset_trans hHull hHullA.
case:(ltngtP d j.+1)=>[hLess|hGreater|hEqual].
- exact:(@current_flat_affine_plane_support_zero R h2 n d j.+1 hLess
    (fun _=>True)
    (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
      (inner_norm (@euclidean_inner_productP R n)) x) A hA T hFlat hSupport).
- by rewrite leqNgt hGreater in hd.
- subst d;exact:(@current_flat_affine_cycle_zero R h2 n j A hA T hFlat
    hSupport hClosed).
Qed.
