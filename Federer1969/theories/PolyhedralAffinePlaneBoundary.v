(** Federer (1969), 4.1.32, p. 392, first
    proposition: a flat current of degree m > 0,
    supported in an m-dimensional affine plane, is
    integral polyhedral if its boundary is integral polyhedral.
    Reduce to R^m as printed. The compact top-degree
    point-join identity and affine preservation finish
    the proof. The real-span counterpart is required
    on p. 393.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom AffineMaps AffineSubspaceSpace
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormRegularity
  NormLocalLipschitzScalarProduct GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness EuclideanAffineSmooth AffinePlaneLipschitzSection
  LipschitzUP CurrentSpaces CurrentBoundary CurrentSupportGeometry SmoothCompactSet
  FlatCurrentsUP CurrentLocallyFlatBoundary CurrentLipschitzCompactImage
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBoundary
  CurrentFlatLipschitzSection PolyhedralCurrentAlgebra PolyhedralCurrentUnion
  PolyhedralTopBoundary PolyhedralFlatAffineImages.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralAffinePlaneBoundary.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n j:nat.
Local Notation m:=j.+1.
Local Notation X:=(R_n R m).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R m)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation FullX:=(fun _:X=>True).
Local Notation FullY:=(fun _:Y=>True).
Local Notation hFullX:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation hFullY:=(fun (y:Y) (_:True)=>@norm_full_domain_interior R Y NY y).
Variable A:set Y.
Hypothesis hA:@is_affine_subspace_dim R Y m A.
Variable T:@current_space R h2 n FullY hFullY m.
Hypothesis hFlat:@is_flat_current R h2 n m FullY hFullY T.
Hypothesis hSupport:@current_support R h2 n FullY hFullY m T `<=` A.
Local Notation Boundary:=(@current_boundary R h2 n j FullY hFullY T).

(** Source for [integral_polyhedral_affine_plane_boundary]:
    the original first proposition of 4.1.32, p. 392.
    The current degree is positive; no normality,
    finite-mass or nondegeneracy premise is added. *)
Theorem integral_polyhedral_affine_plane_boundary:
  @is_integral_polyhedral_current R h2 n j FullY hFullY Boundary->
  @is_integral_polyhedral_current R h2 n m FullY hFullY T.
Proof.
move=>hPolyBoundary.
have[f [g [hF [hG [hCancel hRange]]]]]:=
  @affine_plane_lipschitz_section_exists R n m A hA.
pose hFImage:=fun (x:X) (_:FullX x)=>I.
pose hGImage:=fun (y:Y) (_:FullY y)=>I.
pose hFSmooth:=@euclidean_affine_map_smooth R m n FullX hFullX f hF.
pose hGSmooth:=@euclidean_affine_map_smooth R n m FullY hFullY g hG.
pose hFLocal:=@norm_class_one_locally_metric_lipschitz R X Y NX NY hNX hNY
  FullX f ((@norm_class_firstP R X Y NX NY hNX hNY FullX f).1 (hFSmooth 1%N)).
pose hGLocal:=@norm_class_one_locally_metric_lipschitz R Y X NY NX hNY hNX
  FullY g ((@norm_class_firstP R Y X NY NX hNY hNX FullY g).1 (hGSmooth 1%N)).
pose S:=@CurrentFlatLipschitzPushforward.value R h2 n m m FullY FullX
  hFullY hFullX g hGImage hGLocal T hFlat.
pose hS:=proj1 (@CurrentFlatLipschitzPushforward.laws R h2 n m m FullY FullX
  hFullY hFullX g hGImage hGLocal T hFlat).
pose hBT:=@flat_current_boundary R h2 n j FullY hFullY T hFlat.
have hPolyImage:=@integral_polyhedral_flat_affine_image R h2 n m j g hG
  hGLocal Boundary hBT hPolyBoundary.
have hBoundaryS:=@current_flat_lipschitz_pushforward_boundary R h2 n m j
  FullY FullX hFullY hFullX g hGImage hGLocal T hFlat hBT.
have hPolyBS:@is_integral_polyhedral_current R h2 m j FullX hFullX
    (@current_boundary R h2 m j FullX hFullX S).
  by rewrite hBoundaryS.
have[K hKS]:=hS.
pose hCompactS:=@flat_supported_current_compact R h2 m m FullX hFullX K S hKS.
have hPolyS:=@integral_polyhedral_top_boundary R h2 m j S hCompactS
  (erefl m) hPolyBS.
have hImageSupport:@current_support R h2 n FullY hFullY m T `<=` f @` FullX.
  move=>y hy;have[x hxy]:=(hRange y).2 (@hSupport y hy).
  by exists x.
have hRecover:=@current_flat_lipschitz_section_supported_fixed R h2 m n m
  FullX FullY hFullX hFullY f g hFImage hGImage hFLocal hGLocal
  (fun x (_:FullX x)=>hCancel x) T hFlat hImageSupport.
rewrite hRecover.
exact:(@integral_polyhedral_flat_affine_image R h2 m n m f hF
  hFLocal S hS hPolyS).
Qed.

(** Source for [real_polyhedral_affine_plane_boundary]:
    the first proposition with the real polyhedral class,
    required by the last paragraph of 4.1.32, p. 393.
    The same positive-degree and original support hypotheses
    are retained. *)
Theorem real_polyhedral_affine_plane_boundary:
  @is_polyhedral_current R h2 n j FullY hFullY Boundary->
  @is_polyhedral_current R h2 n m FullY hFullY T.
Proof.
move=>hPolyBoundary.
have[f [g [hF [hG [hCancel hRange]]]]]:=
  @affine_plane_lipschitz_section_exists R n m A hA.
pose hFImage:=fun (x:X) (_:FullX x)=>I.
pose hGImage:=fun (y:Y) (_:FullY y)=>I.
pose hFSmooth:=@euclidean_affine_map_smooth R m n FullX hFullX f hF.
pose hGSmooth:=@euclidean_affine_map_smooth R n m FullY hFullY g hG.
pose hFLocal:=@norm_class_one_locally_metric_lipschitz R X Y NX NY hNX hNY
  FullX f ((@norm_class_firstP R X Y NX NY hNX hNY FullX f).1 (hFSmooth 1%N)).
pose hGLocal:=@norm_class_one_locally_metric_lipschitz R Y X NY NX hNY hNX
  FullY g ((@norm_class_firstP R Y X NY NX hNY hNX FullY g).1 (hGSmooth 1%N)).
pose S:=@CurrentFlatLipschitzPushforward.value R h2 n m m FullY FullX
  hFullY hFullX g hGImage hGLocal T hFlat.
pose hS:=proj1 (@CurrentFlatLipschitzPushforward.laws R h2 n m m FullY FullX
  hFullY hFullX g hGImage hGLocal T hFlat).
pose hBT:=@flat_current_boundary R h2 n j FullY hFullY T hFlat.
have hPolyImage:=@real_polyhedral_flat_affine_image R h2 n m j g hG
  hGLocal Boundary hBT hPolyBoundary.
have hBoundaryS:=@current_flat_lipschitz_pushforward_boundary R h2 n m j
  FullY FullX hFullY hFullX g hGImage hGLocal T hFlat hBT.
have hPolyBS:@is_polyhedral_current R h2 m j FullX hFullX
    (@current_boundary R h2 m j FullX hFullX S).
  by rewrite hBoundaryS.
have[K hKS]:=hS.
pose hCompactS:=@flat_supported_current_compact R h2 m m FullX hFullX K S hKS.
have hPolyS:=@real_polyhedral_top_boundary R h2 m j S hCompactS
  (erefl m) hPolyBS.
have hImageSupport:@current_support R h2 n FullY hFullY m T `<=` f @` FullX.
  move=>y hy;have[x hxy]:=(hRange y).2 (@hSupport y hy).
  by exists x.
have hRecover:=@current_flat_lipschitz_section_supported_fixed R h2 m n m
  FullX FullY hFullX hFullY f g hFImage hGImage hFLocal hGLocal
  (fun x (_:FullX x)=>hCancel x) T hFlat hImageSupport.
rewrite hRecover.
exact:(@real_polyhedral_flat_affine_image R h2 m n m f hF
  hFLocal S hS hPolyS).
Qed.
End PolyhedralAffinePlaneBoundary.
