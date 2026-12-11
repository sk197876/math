(** Federer (1969), 4.1.32, p. 393: reverse
    a positive-dimensional oriented convex cell without
    changing the literal definition of a cell. Reflect
    its original finite-inequality source region and
    precompose its affine map with the same reflection.
    The determinant-minus-one current identity and the
    old compact composition/linearity laws give precisely
    the negative current. Dimension zero is deliberately
    excluded: an affine image cannot reverse E^0.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import CurrentCartesianMapPullback CurrentDensityUP
  Hom AffineMaps RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanLinearMaps
  EuclideanAffineSmooth EuclideanOrientationReflection CurrentSpaces
  CurrentCartesianMapClass CurrentJoinAffineSourcePushforward
  CurrentCompactPushforwardAlgebra CurrentCompactCurrentArithmetic
  CurrentCompactMapNegation CompactAffineCurrentComposition
  EuclideanCharacteristicRestriction EuclideanRestrictedCompactSupport EuclideanRestrictionLaws
  EuclideanRestrictedCurrentSets EuclideanReflectionRestrictedCurrent
  PolyhedralConvexCellDefinitions CompactPolyhedralLinearInvolution.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [oriented_convex_cell_negate]: every
    positive-dimensional literal oriented convex cell has
    its negative as another literal cell, supporting the
    positive coefficients in the last proposition of
    4.1.32, p. 393. Singular affine images and
    empty or lower-dimensional source regions are allowed.
    No signed-point convention is inserted in degree zero. *)
Theorem oriented_convex_cell_negate (R:realType) (h2:(1+1:R)!=0)
    n j (T:@full_current_space R h2 n j.+1):
  @is_oriented_convex_cell R h2 n j.+1 T->
    @is_oriented_convex_cell R h2 n j.+1 (-T).
Proof.
move=>[W [hRegion [f [hF ->]]]].
pose m:=j.+1.
pose X:=R_n R m.
pose Y:=R_n R n.
pose NX:=inner_norm (@euclidean_inner_productP R m).
pose NY:=inner_norm (@euclidean_inner_productP R n).
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R m).
pose hNY:=inner_norm_real_norm (@euclidean_inner_productP R n).
pose FullX:set X:=fun _=>True.
pose FullY:set Y:=fun _=>True.
pose hFullX:=fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x.
pose hFullY:=fun (y:Y) (_:True)=>@norm_full_domain_interior R Y NY y.
have[r [_ [hCancel hDet]]]:=@euclidean_orientation_reflection_exists R m (ltn0Sn j).
pose hR:=@linear_affine_map R X X (hom_as_linear r).
pose WR:=r @` W.
pose hRegionR:=@compact_polyhedral_linear_involution_image R m r W hCancel hRegion.
pose hMeas:=@compact_euclidean_region_measurable R m W hRegion.1.
pose hMeasR:=@compact_euclidean_region_measurable R m WR hRegionR.1.
pose hRegionRR:=@compact_polyhedral_linear_involution_image R m r WR hCancel hRegionR.
pose hMeasRR:=@compact_euclidean_region_measurable R m (r @` WR) hRegionRR.1.
pose S:=@euclidean_fundamental_restricted_current R h2 m W hMeas.
pose SR:=@euclidean_fundamental_restricted_current R h2 m WR hMeasR.
pose hS:=@compact_euclidean_restricted_current_compact R h2 m W hMeas hRegion.1.
pose hSR:=@compact_euclidean_restricted_current_compact R h2 m WR hMeasR hRegionR.1.
pose RS:=@current_join_affine_current R h2 m m r hR m SR hSR.
pose hRS:=@current_join_affine_current_compact R h2 m m r hR m SR hSR.
have hDouble:r @` WR=W.
  apply/seteqP;split.
  - move=>y [x [z hz <-] <-];by rewrite hCancel.
  - move=>x hx;exists (r x);last exact:hCancel.
    by exists x.
have hBack:=@euclidean_restricted_current_set_congruence R h2 m
  (r @` WR) W hMeasRR hMeas hDouble.
have hReflect:RS= -S.
  have h:=@euclidean_reflection_restricted_current R h2 m r hCancel hDet
    WR hMeasR hRegionR.1 hSR hMeasRR.
  by rewrite hBack in h.
pose g:=fun x:X=>f (r x).
have hG:is_affine_map g.
  move=>x y a b hab;rewrite /g (hR x y a b hab).
  exact:(hF (r x) (r y) a b hab).
have hComposition:=@current_join_affine_composition R h2 m m n
  r f hR hF hG m SR hSR hRS.
have hNegative:@compact (real_norm_metric_space hNX)
    (@current_support R h2 m FullX hFullX m (-S)).
  have h:=@current_compact_scaled_support R h2 m m FullX hFullX S (-1) hS.
  by rewrite scaleN1r in h.
pose hFS:=@current_cartesian_factor_open_class R m n FullX hFullX f
  (@euclidean_affine_map_smooth R m n FullX hFullX f hF).
have hInput:=@current_compact_map_pushforward_congruence R h2 m n
  FullX FullY hFullX hFullY f (fun _ _=>Logic.I) hFS m
  RS (-S) hRS hNegative hReflect.
have hMinus:=@current_compact_map_negative_image R h2 m n FullX FullY
  hFullX hFullY f (fun _ _=>Logic.I) hFS m S hS hNegative.
have hCell:@polyhedral_oriented_cell_image R h2 n m WR hRegionR.1 g hG=
    -(@polyhedral_oriented_cell_image R h2 n m W hRegion.1 f hF).
  change (@current_join_affine_current R h2 m n g hG m SR hSR=
    -(@current_join_affine_current R h2 m n f hF m S hS)).
  exact:eq_trans hComposition (eq_trans hInput hMinus).
exists WR,hRegionR,g,hG;exact:esym hCell.
Qed.
