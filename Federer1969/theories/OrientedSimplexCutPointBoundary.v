(** Federer (1969), 4.1.32, p. 393: for a genuine
    simplex T and every point v of its full vertex hull,
    T=delta_v join boundary T. This is the exact identity before
    the printed halfspace split, proved from preceding join and
    support-plane laws.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentBoundary CurrentDirac
  CurrentCompactElementaryPushforwards CurrentCompactBoundarySmooth
  CurrentJoinSealed OrientedSimplexCurrentSealed OrientedSimplexCurrentLaws
  OrientedSimplexNormal OrientedSimplexHullSupport CurrentSimplexFrame
  PolyhedralCurrentGenerators NondegenerateSimplexPlane
  NormalAffinePlanePointJoinBoundary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [oriented_simplex_cut_point_boundary]: the literal
    T=delta_v join boundary T with v in the original hull K,
    Federer 4.1.32, p. 393. The nondegenerate case is separated
    from the already proved vanishing of dependent simplexes. *)
Theorem oriented_simplex_cut_point_boundary (R:realType) (h2:(1+1:R)!=0)
    n j (vertices:'I_(j.+2)->R_n R n) (v:R_n R n)
    (hIndependent:@is_nondegenerate_current_simplex R n j.+1 vertices)
    (hv:@polyhedral_simplex_vertex_hull R n j.+1 vertices v):
  @OrientedSimplexCurrent.value R h2 n j.+1 vertices=
    @CurrentJoin.value R h2 n 0%N j
      (@dirac_current R h2 n (fun _=>True)
        (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
          (inner_norm (@euclidean_inner_productP R n)) x) v)
      (@current_boundary R h2 n j (fun _=>True)
        (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
          (inner_norm (@euclidean_inner_productP R n)) x)
        (@OrientedSimplexCurrent.value R h2 n j.+1 vertices))
      (@current_compact_dirac_support R h2 n (fun _=>True)
        (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
          (inner_norm (@euclidean_inner_productP R n)) x) v I)
      (@current_compact_boundary_compact R h2 n j (fun _=>True)
        (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
          (inner_norm (@euclidean_inner_productP R n)) x)
        (@OrientedSimplexCurrent.value R h2 n j.+1 vertices)
        (@oriented_simplex_current_normal R h2 n j.+1 vertices).2).
Proof.
have[A [hA hHull]]:=@nondegenerate_simplex_plane_exists R n j.+1
  vertices hIndependent.
apply:(@normal_affine_plane_point_join_boundary R h2 n j A hA
  (@OrientedSimplexCurrent.value R h2 n j.+1 vertices)
  (@oriented_simplex_current_normal R h2 n j.+1 vertices)).
- exact:subset_trans (@oriented_simplex_current_hull_support R h2 n j.+1
    vertices) hHull.
- exact:hHull v hv.
Qed.
