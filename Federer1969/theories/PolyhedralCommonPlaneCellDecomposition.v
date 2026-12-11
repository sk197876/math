(** Federer (1969), 4.1.32, p. 393: finish
    the positive-cell decomposition when the original
    polyhedral chain is carried by one
    m-dimensional affine plane. The old orthogonal
    coordinates reduce it to the top-dimensional
    case, and the actual affine section
    preserves each mass and lower-plane intersection.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom AffineMaps RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AffineSubspaceSpace
  CurrentSpaces CurrentSupportGeometry CurrentMassSealed
  CurrentJoinAffineSourcePushforward CurrentNormalOriginalFlat
  CompactRepresentedCurrentMass PolyhedralCurrentUnion PolyhedralNormal
  PolyhedralCompactAffineImages PolyhedralCellDecompositionUP
  TopPolyhedralConvexCellDecomposition OrientedConvexCellGeometry
  ConvexCellDecompositionAffine AffinePlaneNonexpandingSection
  CompactAffineSectionRecovery CompactAffineImageSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralCommonPlaneCellDecomposition.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n j:nat.
Local Notation m:=j.+1.
Local Notation Full:=(fun d=>fun _:R_n R d=>True).
Local Notation hFull:=(fun (d:nat) (x:R_n R d) (_:True)=>
  @norm_full_domain_interior R (R_n R d)
    (inner_norm (@euclidean_inner_productP R d)) x).
Local Notation C:=(@current_space R h2 n (Full n) (hFull n) m).
Variable A:set (R_n R n).
Hypothesis hA:@is_affine_subspace_dim R (R_n R n) m A.
Variable T:C.
Hypothesis hSupport:@current_support R h2 n (Full n) (hFull n) m T `<=` A.

(** Source for [integral_polyhedral_common_plane_cell_decomposition_supported]:
    an original positive-degree integral polyhedral
    current carried by one m-plane has
    the exact finite positive-integer cell decomposition,
    mass sum and (m-1)-plane intersection clauses
    of 4.1.32, p. 393. The
    plane, compact index and current may be
    unrelated to the origin; zero currents
    and empty compact indices remain allowed. *)
Theorem integral_polyhedral_common_plane_cell_decomposition_supported:
  @is_integral_polyhedral_current R h2 n m (Full n) (hFull n) T->
  exists q (r:'I_q->nat) (E:'I_q->C),
    @is_integral_convex_cell_decomposition R h2 n j T q r E /\
    forall i,@current_support R h2 n (Full n) (hFull n) m (E i) `<=` A.
Proof.
move=>hPoly.
have[f [g [hF [hG [hCancel [hRange [hIsometry hProjection]]]]]]]:=
  @affine_plane_nonexpanding_section_exists R n m A hA.
have hFNonexpanding:forall x y,
    inner_norm (@euclidean_inner_productP R n) (f x-f y)<=
    inner_norm (@euclidean_inner_productP R m) (x-y).
  by move=>x y;rewrite hIsometry.
have hNormal:=@integral_polyhedral_union_normal R h2 n m (Full n) (hFull n) T hPoly.
pose hCompact:=hNormal.2.
pose hFlat:=@current_normal_original_flat R h2 n m (Full n) (hFull n) T hNormal.
pose S:=@current_join_affine_current R h2 n m g hG m T hCompact.
pose hS:=@current_join_affine_current_compact R h2 n m g hG m T hCompact.
have hSIntegral:=@integral_polyhedral_compact_affine_image R h2 n m m g hG
  T hCompact hPoly.
have hSNormal:=@integral_polyhedral_union_normal R h2 m m (Full m) (hFull m) S hSIntegral.
have hSFinite:=@compact_represented_current_finite_mass R h2 m m
  (Full m) (hFull m) S hSNormal.1.1 hSNormal.2.
have hImageSupport:@current_support R h2 n (Full n) (hFull n) m T `<=` f @` (Full m).
  move=>y hy;have[x hxy]:=(hRange y).2 (@hSupport y hy).
  by exists x.
have hRecover:=@compact_affine_section_support_recovery R h2 m n m f g hF hG
  hCancel T hFlat hCompact hImageSupport.
have[L hL]:=hSIntegral.
have[q [r [H hDecomposition]]]:=
  @integral_top_polyhedral_convex_cell_decomposition R h2 j L S hL.
case:hDecomposition=>hPositive hCell hCurrent hMass hPair.
pose hHi:=fun i=>(@oriented_convex_cell_normal R h2 m m (H i) (hCell i)).2.
pose E:=fun i=>@current_join_affine_current R h2 m n f hF m (H i) (hHi i).
have[hMembers [hValue [hMassSum hIntersections]]]:=
  @convex_cell_decomposition_affine_section_laws R h2 m n j f g hF hG hCancel
    hFNonexpanding hProjection S hS hSFinite q H hCell (fun i=>(r i)%:R)
    hCurrent hMass hPair.
exists q,r,E;split.
- constructor.
  + exact:hPositive.
  + exact:hMembers.
  + exact:eq_trans hRecover hValue.
  + by rewrite hRecover hMassSum.
  + exact:hIntersections.
- move=>i y hy.
  have[x hx hxy]:=@current_join_affine_current_support R h2 m n f hF m
    (H i) (hHi i) y hy.
  apply:(hRange y).1;by exists x.
Qed.

(** Source for [real_polyhedral_common_plane_cell_decomposition_supported]:
    the same complete containing-plane decomposition
    for the original real polyhedral class,
    with arbitrary positive real coefficients,
    exactly the final paragraph of 4.1.32,
    p. 393. No integral-current premise is
    added to the real statement. *)
Theorem real_polyhedral_common_plane_cell_decomposition_supported:
  @is_polyhedral_current R h2 n m (Full n) (hFull n) T->
  exists q (r:'I_q->R) (E:'I_q->C),
    @is_real_convex_cell_decomposition R h2 n j T q r E /\
    forall i,@current_support R h2 n (Full n) (hFull n) m (E i) `<=` A.
Proof.
move=>hPoly.
have[f [g [hF [hG [hCancel [hRange [hIsometry hProjection]]]]]]]:=
  @affine_plane_nonexpanding_section_exists R n m A hA.
have hFNonexpanding:forall x y,
    inner_norm (@euclidean_inner_productP R n) (f x-f y)<=
    inner_norm (@euclidean_inner_productP R m) (x-y).
  by move=>x y;rewrite hIsometry.
have hNormal:=@real_polyhedral_union_normal R h2 n m (Full n) (hFull n) T hPoly.
pose hCompact:=hNormal.2.
pose hFlat:=@current_normal_original_flat R h2 n m (Full n) (hFull n) T hNormal.
pose S:=@current_join_affine_current R h2 n m g hG m T hCompact.
pose hS:=@current_join_affine_current_compact R h2 n m g hG m T hCompact.
have hSReal:=@real_polyhedral_compact_affine_image R h2 n m m g hG T hCompact hPoly.
have hSNormal:=@real_polyhedral_union_normal R h2 m m (Full m) (hFull m) S hSReal.
have hSFinite:=@compact_represented_current_finite_mass R h2 m m
  (Full m) (hFull m) S hSNormal.1.1 hSNormal.2.
have hImageSupport:@current_support R h2 n (Full n) (hFull n) m T `<=` f @` (Full m).
  move=>y hy;have[x hxy]:=(hRange y).2 (@hSupport y hy).
  by exists x.
have hRecover:=@compact_affine_section_support_recovery R h2 m n m f g hF hG
  hCancel T hFlat hCompact hImageSupport.
have[L hL]:=hSReal.
have[q [r [H hDecomposition]]]:=
  @real_top_polyhedral_convex_cell_decomposition R h2 j L S hL.
case:hDecomposition=>hPositive hCell hCurrent hMass hPair.
pose hHi:=fun i=>(@oriented_convex_cell_normal R h2 m m (H i) (hCell i)).2.
pose E:=fun i=>@current_join_affine_current R h2 m n f hF m (H i) (hHi i).
have[hMembers [hValue [hMassSum hIntersections]]]:=
  @convex_cell_decomposition_affine_section_laws R h2 m n j f g hF hG hCancel
    hFNonexpanding hProjection S hS hSFinite q H hCell r hCurrent hMass hPair.
exists q,r,E;split.
- constructor.
  + exact:hPositive.
  + exact:hMembers.
  + exact:eq_trans hRecover hValue.
  + by rewrite hRecover hMassSum.
  + exact:hIntersections.
- move=>i y hy.
  have[x hx hxy]:=@current_join_affine_current_support R h2 m n f hF m
    (H i) (hHi i) y hy.
  apply:(hRange y).1;by exists x.
Qed.

(** Source for [integral_polyhedral_common_plane_cell_decomposition]:
    the original positive-integer current, mass and
    intersection conclusion within one containing plane,
    Federer 4.1.32, p. 393. The
    stronger cell-support law is retained separately
    for assembling distinct planes. *)
Theorem integral_polyhedral_common_plane_cell_decomposition:
  @is_integral_polyhedral_current R h2 n m (Full n) (hFull n) T->
  exists q (r:'I_q->nat) (E:'I_q->C),
    @is_integral_convex_cell_decomposition R h2 n j T q r E.
Proof.
move=>hPoly;have[q [r [E [hLaw _]]]]:=
  integral_polyhedral_common_plane_cell_decomposition_supported hPoly.
by exists q,r,E.
Qed.

(** Source for [real_polyhedral_common_plane_cell_decomposition]:
    the original real-coefficient version of the
    same one-plane conclusion, exactly the final
    paragraph of 4.1.32, p. 393. *)
Theorem real_polyhedral_common_plane_cell_decomposition:
  @is_polyhedral_current R h2 n m (Full n) (hFull n) T->
  exists q (r:'I_q->R) (E:'I_q->C),
    @is_real_convex_cell_decomposition R h2 n j T q r E.
Proof.
move=>hPoly;have[q [r [E [hLaw _]]]]:=
  real_polyhedral_common_plane_cell_decomposition_supported hPoly.
by exists q,r,E.
Qed.
End PolyhedralCommonPlaneCellDecomposition.
