(** Federer (1969), 4.1.32, p. 393: the
    affine image of an original oriented convex
    cell is again a literal cell. Compose
    its original affine presentation with the
    given affine map; do not replace its
    Euclidean restriction by a new current.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import CurrentDensityUP
  Hom AffineMaps RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentSupportGeometry
  CurrentJoinAffineSourcePushforward EuclideanCharacteristicRestriction
  EuclideanRestrictedCompactSupport PolyhedralConvexCellDefinitions
  CompactAffineCurrentComposition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [oriented_convex_cell_affine_image]:
    retain literal convex cells under the affine
    coordinate changes of the final proposition
    of 4.1.32, p. 393. The affine
    target map may be singular, and the
    source degree may be zero. *)
Theorem oriented_convex_cell_affine_image (R:realType) (h2:(1+1:R)!=0)
    n nu m (f:R_n R n->R_n R nu) (hF:is_affine_map f)
    (T:@full_current_space R h2 n m)
    (hT:@compact (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))
      (@current_support R h2 n (fun _=>True)
        (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
          (inner_norm (@euclidean_inner_productP R n)) x) m T)):
  @is_oriented_convex_cell R h2 n m T->
  @is_oriented_convex_cell R h2 nu m
    (@current_join_affine_current R h2 n nu f hF m T hT).
Proof.
move=>[W [hRegion [a [hA hValue]]]];subst T.
have hComposite:is_affine_map (fun x=>f (a x)).
  by move=>x y c d hcd;rewrite (hA x y c d hcd) (hF _ _ c d hcd).
exists W,hRegion,(fun x=>f (a x)),hComposite.
unfold polyhedral_oriented_cell_image.
symmetry;exact:(@current_join_affine_composition R h2 m n nu a f hA hF
  hComposite m
  (@euclidean_fundamental_restricted_current R h2 m W
    (@compact_euclidean_region_measurable R m W hRegion.1))
  (@compact_euclidean_restricted_current_compact R h2 m W
    (@compact_euclidean_region_measurable R m W hRegion.1) hRegion.1) hT).
Qed.
