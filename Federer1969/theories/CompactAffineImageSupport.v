(** Federer (1969), 4.1.32, p. 393: transport
    the pairwise lower-plane intersection clause through
    actual affine current images. This abbreviation
    retains the exact support inclusion of
    4.1.7, p. 359, for the compact
    affine-current operation already used in
    4.1.11.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import CurrentCartesianMapPullback CurrentDensityUP
  Hom AffineMaps RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanAffineSmooth
  CurrentSpaces CurrentSupportGeometry CurrentPushforwardSupport CurrentCompactMapProper
  CurrentJoinAffineSourcePushforward CurrentCartesianMapClass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_join_affine_current_support]:
    the support of the original compact affine
    image lies in the affine image of
    the original support, used by 4.1.32,
    p. 393. The input is any compact
    current; no finite-mass premise is needed. *)
Theorem current_join_affine_current_support (R:realType) (h2:(1+1:R)!=0)
    n nu (f:R_n R n->R_n R nu) (hF:is_affine_map f) m
    (T:@full_current_space R h2 n m)
    (hT:@compact (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))
      (@current_support R h2 n (fun _=>True)
        (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
          (inner_norm (@euclidean_inner_productP R n)) x) m T)):
  @current_support R h2 nu (fun _=>True)
    (fun (x:R_n R nu) (_:True)=>@norm_full_domain_interior R (R_n R nu)
      (inner_norm (@euclidean_inner_productP R nu)) x) m
    (@current_join_affine_current R h2 n nu f hF m T hT)
    `<=` f @` (@current_support R h2 n (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) m T).
Proof.
pose hSmooth:=@current_cartesian_factor_open_class R n nu (fun _=>True)
  (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
    (inner_norm (@euclidean_inner_productP R n)) x) f
  (@euclidean_affine_map_smooth R n nu (fun _=>True)
    (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
      (inner_norm (@euclidean_inner_productP R n)) x) f hF).
exact:(@current_pushforward_support_image R h2 n nu m (fun _=>True) (fun _=>True)
  (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
    (inner_norm (@euclidean_inner_productP R n)) x)
  (fun (x:R_n R nu) (_:True)=>@norm_full_domain_interior R (R_n R nu)
    (inner_norm (@euclidean_inner_productP R nu)) x) T f (fun _ _=>I) hSmooth
  (@current_compact_map_proper R h2 n nu m (fun _=>True) (fun _=>True)
    (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
      (inner_norm (@euclidean_inner_productP R n)) x) T f (fun _ _=>I)
    (norm_class_continuous (hSmooth 0%N)) hT)).
Qed.
