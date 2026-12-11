(** Federer (1969), 4.1.32, p. 393: the
    original compact finite-linear-inequality regions in
    R^m and their affine current images in R^n.
    These independent membership predicates use the
    actual original Euclidean restriction and opaque
    pushforward, without a triangulation construction.
     *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import CurrentDensityUP
  Hom AffineMaps RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces EuclideanCharacteristicRestriction
  EuclideanRestrictedCompactSupport CurrentJoinAffineSourcePushforward.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [is_compact_polyhedral_region]: the
    original compact W in R^m defined by
    finitely many linear inequalities, exactly the
    fifth proposition of 4.1.32, p. 393.
    The source dimension is m, as corrected
    in the published erratum. *)
Definition is_compact_polyhedral_region (R:realType) m (W:set (R_n R m)):Prop:=
  @compact (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R m))) W /\
  exists q (a:'I_q->Hom (R_n R m) R^o) (c:'I_q->R),
    forall x,W x<->forall i,a i x<=c i.

(** Source for [polyhedral_oriented_cell_image]: the
    actual affine current image of E^m restricted
    to the original compact W, called an
    oriented convex m-cell in 4.1.32, p. 393.
    Both source compactness and measurability are proved;
    no new selected geometric realisation is exposed. *)
Definition polyhedral_oriented_cell_image (R:realType) (h2:(1+1:R)!=0)
    n m (W:set (R_n R m))
    (hW:@compact (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R m))) W)
    (f:R_n R m->R_n R n) (hf:is_affine_map f):
    @full_current_space R h2 n m:=
  @current_join_affine_current R h2 m n f hf m
    (@euclidean_fundamental_restricted_current R h2 m W
      (@compact_euclidean_region_measurable R m W hW))
    (@compact_euclidean_restricted_current_compact R h2 m W
      (@compact_euclidean_region_measurable R m W hW) hW).

(** Source for [is_oriented_convex_cell]: the literal
    original affine-image definition of oriented convex
    cells, Federer 4.1.32, p. 393.
    The existential region and affine map serve
    as membership witnesses, not canonical constructions. *)
Definition is_oriented_convex_cell (R:realType) (h2:(1+1:R)!=0) n m
    (T:@full_current_space R h2 n m):Prop:=
  exists (W:set (R_n R m)) (hRegion:is_compact_polyhedral_region W)
    (f:R_n R m->R_n R n) (hf:is_affine_map f),
    T=@polyhedral_oriented_cell_image R h2 n m W hRegion.1 f hf.
