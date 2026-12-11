(** Federer (1969), 4.1.32, pp. 392–393:
    the original compact affine-current abbreviation
    preserves both polyhedral classes. This comparison
    changes only the smoothness evidence in the
    already proved affine image law.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom AffineMaps RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanAffineSmooth CurrentSpaces CurrentSupportGeometry
  CurrentJoinAffineSourcePushforward CurrentCompactPushforwardAlgebra
  CurrentPushforwardDataIndependence PolyhedralCurrentUnion PolyhedralAffineImages.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section PolyhedralCompactAffineImages.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n nu m:nat.
Local Notation Full:=(fun d=>fun _:R_n R d=>True).
Local Notation hFull:=(fun (d:nat) (x:R_n R d) (_:True)=>
  @norm_full_domain_interior R (R_n R d)
    (inner_norm (@euclidean_inner_productP R d)) x).
Variable f:R_n R n->R_n R nu.
Hypothesis hF:is_affine_map f.
Variable T:@current_space R h2 n (Full n) (hFull n) m.
Hypothesis hT:@compact (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n)))
  (@current_support R h2 n (Full n) (hFull n) m T).
Local Notation P:=(@current_join_affine_current R h2 n nu f hF m T hT).

(** Source for [integral_polyhedral_compact_affine_image]:
    the compact affine image preserves the full
    integral polyhedral union, supporting the containing-
    plane reduction in 4.1.32, p. 393.
    Compactness evidence is arbitrary. *)
Theorem integral_polyhedral_compact_affine_image:
  @is_integral_polyhedral_current R h2 n m (Full n) (hFull n) T->
  @is_integral_polyhedral_current R h2 nu m (Full nu) (hFull nu) P.
Proof.
move=>hPoly.
have hImage:=@integral_polyhedral_affine_union R h2 n nu m f hF T hT hPoly.
have hEqual:P=@current_compact_map_pushforward R h2 n nu (Full n) (Full nu)
    (hFull n) (hFull nu) f (fun _ _=>I)
    (@euclidean_affine_map_smooth R n nu (Full n) (hFull n) f hF) m T hT.
  exact:current_pushforward_data_independent.
by rewrite hEqual.
Qed.

(** Source for [real_polyhedral_compact_affine_image]:
    the same original compact affine image preserves
    the real polyhedral union, required by the
    final paragraph of 4.1.32, p. 393. *)
Theorem real_polyhedral_compact_affine_image:
  @is_polyhedral_current R h2 n m (Full n) (hFull n) T->
  @is_polyhedral_current R h2 nu m (Full nu) (hFull nu) P.
Proof.
move=>hPoly.
have hImage:=@real_polyhedral_affine_union R h2 n nu m f hF T hT hPoly.
have hEqual:P=@current_compact_map_pushforward R h2 n nu (Full n) (Full nu)
    (hFull n) (hFull nu) f (fun _ _=>I)
    (@euclidean_affine_map_smooth R n nu (Full n) (hFull n) f hF) m T hT.
  exact:current_pushforward_data_independent.
by rewrite hEqual.
Qed.
End PolyhedralCompactAffineImages.
