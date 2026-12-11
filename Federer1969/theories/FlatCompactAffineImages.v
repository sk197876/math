(** Federer (1969), 4.1.32, p. 393: compare
    the already defined compact affine image and
    the original flat Lipschitz image. Smooth
    agreement and proof independence supply the
    identity; no implementation of either operation
    is unfolded.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import CurrentCartesianMapPullback CurrentDensityUP
  Hom AffineMaps RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanAffineSmooth LipschitzUP
  CurrentSpaces CurrentSupportGeometry FlatCurrentsUP CurrentLipschitzCompactImage
  CurrentCartesianMapClass CurrentJoinAffineSourcePushforward
  CurrentCompactPushforwardAlgebra CurrentPushforwardDataIndependence
  CurrentCompactLipschitzPushforwardSmooth CurrentFlatLipschitzPushforwardSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [flat_current_compact_affine_image]:
    the global flat image is the original
    compact affine image, supporting the affine
    section recovery in 4.1.32, p. 393.
    All original flat currents and all compactness
    witnesses are accepted; no mass is assumed. *)
Theorem flat_current_compact_affine_image (R:realType) (h2:(1+1:R)!=0)
    n nu m (f:R_n R n->R_n R nu) (hF:is_affine_map f)
    (hLocal:@is_locally_metric_lipschitz R
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R nu)))
      (fun _=>True) f)
    (T:@full_current_space R h2 n m)
    (hFlat:@is_flat_current R h2 n m (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) T)
    (hT:@compact (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))
      (@current_support R h2 n (fun _=>True)
        (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
          (inner_norm (@euclidean_inner_productP R n)) x) m T)):
  @CurrentFlatLipschitzPushforward.value R h2 n nu m (fun _=>True) (fun _=>True)
    (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
      (inner_norm (@euclidean_inner_productP R n)) x)
    (fun (x:R_n R nu) (_:True)=>@norm_full_domain_interior R (R_n R nu)
      (inner_norm (@euclidean_inner_productP R nu)) x)
    f (fun _ _=>I) hLocal T hFlat=
  @current_join_affine_current R h2 n nu f hF m T hT.
Proof.
have[K hK]:=hFlat.
pose hFull:=fun (d:nat) (x:R_n R d) (_:True)=>@norm_full_domain_interior R
  (R_n R d) (inner_norm (@euclidean_inner_productP R d)) x.
pose hSmooth:=@current_cartesian_factor_open_class R n nu (fun _=>True) (hFull n) f
  (@euclidean_affine_map_smooth R n nu (fun _=>True) (hFull n) f hF).
rewrite (@CurrentFlatLipschitzPushforward.compact_value R h2 n nu m
  (fun _=>True) (fun _=>True) (hFull n) (hFull nu) f (fun _ _=>I) hLocal
  T hFlat K hK).
rewrite (@current_compact_lipschitz_pushforward_smooth R h2 n nu m
  (fun _=>True) (fun _=>True) (hFull n) (hFull nu) f (fun _ _=>I) hLocal
  K T hK hSmooth).
exact:current_pushforward_data_independent.
Qed.
