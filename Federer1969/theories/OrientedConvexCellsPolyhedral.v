(** Federer (1969), 4.1.32, p. 393: the original
    affine images of the finite-inequality Euclidean regions are
    oriented convex cells and integral polyhedral currents.
    The same actual cells lie in the real polyhedral class.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import CurrentDensityUP EuclideanCharacteristicRestriction
  Hom AffineMaps RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanAffineSmooth CurrentSpaces
  CurrentCompactPushforwardAlgebra CurrentPushforwardDataIndependence
  CurrentJoinAffineSourcePushforward PolyhedralCurrentAlgebra PolyhedralCurrentUnion
  PolyhedralAffineImages PolyhedralConvexCellDefinitions
  PolyhedralFiniteInequalityCurrent EuclideanRestrictedCompactSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [oriented_convex_cell_integral_polyhedral]: every
    literal affine-image cell in the fifth proposition of Federer
    4.1.32, p. 393, is integral polyhedral. Singular affine maps,
    empty regions, m=0 and degrees above ambient dimension remain. *)
Theorem oriented_convex_cell_integral_polyhedral (R:realType)
    (h2:(1+1:R)!=0) n m (T:@full_current_space R h2 n m):
  @is_oriented_convex_cell R h2 n m T->
    @is_integral_polyhedral_current R h2 n m (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) T.
Proof.
move=>[W [hRegion [f [hf ->]]]].
pose Source:=@euclidean_fundamental_restricted_current R h2 m W
  (@compact_euclidean_region_measurable R m W hRegion.1).
pose hSource:=@compact_euclidean_restricted_current_compact R h2 m W
  (@compact_euclidean_region_measurable R m W hRegion.1) hRegion.1.
have hIntegral:@is_integral_polyhedral_current R h2 m m (fun _=>True)
    (fun (x:R_n R m) (_:True)=>@norm_full_domain_interior R (R_n R m)
      (inner_norm (@euclidean_inner_productP R m)) x) Source.
  exists (@polyhedral_region_compact_index R m W hRegion.1).
  exact:integral_polyhedral_finite_inequality_current.
have hImage:=@integral_polyhedral_affine_union R h2 m n m f hf
  Source hSource hIntegral.
have hAgreement:@polyhedral_oriented_cell_image R h2 n m W hRegion.1 f hf=
    @current_compact_map_pushforward R h2 m n (fun _=>True) (fun _=>True)
      (fun (x:R_n R m) (_:True)=>@norm_full_domain_interior R (R_n R m)
        (inner_norm (@euclidean_inner_productP R m)) x)
      (fun (y:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) y)
      f (fun _ _=>Logic.I)
      (@euclidean_affine_map_smooth R m n (fun _=>True)
        (fun (x:R_n R m) (_:True)=>@norm_full_domain_interior R (R_n R m)
          (inner_norm (@euclidean_inner_productP R m)) x) f hf)
      m Source hSource.
  unfold polyhedral_oriented_cell_image,current_join_affine_current,
    current_compact_map_pushforward.
  exact:current_pushforward_data_independent.
rewrite hAgreement;exact:hImage.
Qed.

(** Source for [oriented_convex_cell_real_polyhedral]: retain the
    same original oriented cells for the real version, as required
    by the last paragraph of Federer 4.1.32, p. 393. *)
Theorem oriented_convex_cell_real_polyhedral (R:realType)
    (h2:(1+1:R)!=0) n m (T:@full_current_space R h2 n m):
  @is_oriented_convex_cell R h2 n m T->
    @is_polyhedral_current R h2 n m (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) T.
Proof.
move=>hCell;apply:integral_polyhedral_union_is_polyhedral.
exact:oriented_convex_cell_integral_polyhedral hCell.
Qed.
