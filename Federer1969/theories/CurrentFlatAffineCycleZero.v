(** Federer (1969), 4.1.32, p. 392: a closed
    positive m-dimensional flat current supported in an
    m-dimensional affine plane is zero. This is the
    reduction to R^m and preceding compact top-degree
    constancy used twice in the printed proof.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity NormLocalLipschitzScalarProduct
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  AffineMaps AffineSubspaceSpace AffinePlaneLipschitzSection EuclideanAffineSmooth
  LipschitzUP CurrentSpaces CurrentBoundary CurrentSupportGeometry FlatCurrentsUP
  FlatCurrentUnion CurrentLocallyFlatBoundary CurrentLipschitzCompactImage
  CurrentCompactCurrentArithmetic CurrentCompactTopUniqueness
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzPushforwardBoundary CurrentFlatPushforwardZero
  CurrentFlatLipschitzSection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_flat_affine_cycle_zero]: the
    compact closed top-degree argument on the original
    m-plane in Federer 4.1.32, p. 392. The
    positive-degree qualification is explicit; a degree-zero
    point current need not vanish. No normality or mass
    premise is added to the original flat membership. *)
Theorem current_flat_affine_cycle_zero (R:realType) (h2:(1+1:R)!=0) n j
    (A:set (R_n R n))
    (hA:@is_affine_subspace_dim R (R_n R n) j.+1 A)
    (T:@current_space R h2 n (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) j.+1)
    (hFlat:@is_flat_current R h2 n j.+1 (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) T):
  @current_support R h2 n (fun _=>True)
    (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
      (inner_norm (@euclidean_inner_productP R n)) x) j.+1 T `<=` A->
  @current_boundary R h2 n j (fun _=>True)
    (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
      (inner_norm (@euclidean_inner_productP R n)) x) T=0->T=0.
Proof.
move=>hSupport hClosed.
pose m:=j.+1.
pose X:=R_n R m;pose Y:=R_n R n.
pose NX:=inner_norm (@euclidean_inner_productP R m).
pose NY:=inner_norm (@euclidean_inner_productP R n).
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R m).
pose hNY:=inner_norm_real_norm (@euclidean_inner_productP R n).
pose FullX:set X:=fun _=>True;pose FullY:set Y:=fun _=>True.
pose hFullX:=fun (x:X) (_:FullX x)=>@norm_full_domain_interior R X NX x.
pose hFullY:=fun (y:Y) (_:FullY y)=>@norm_full_domain_interior R Y NY y.
have [f [g [hF [hG [hCancel hRange]]]]]:=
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
pose hZeroY:=@flat_current_zero R h2 n j FullY hFullY.
have hBoundaryS:@current_boundary R h2 m j FullX hFullX S=0.
  have hBoundary:=@current_flat_lipschitz_pushforward_boundary R h2 n m j
    FullY FullX hFullY hFullX g hGImage hGLocal T hFlat hBT.
  have hCongruence:=@current_flat_lipschitz_pushforward_congruence R h2 n m j
    FullY FullX hFullY hFullX g hGImage hGLocal
    (@current_boundary R h2 n j FullY hFullY T) 0 hBT hZeroY hClosed.
  have hZero:=@current_flat_lipschitz_pushforward_zero R h2 n m j
    FullY FullX hFullY hFullX g hGImage hGLocal hZeroY.
  exact:eq_trans hBoundary (eq_trans hCongruence hZero).
have [K hKS]:=hS.
pose hCompactS:=@flat_supported_current_compact R h2 m m FullX hFullX K S hKS.
pose hCompactZero:=@current_compact_zero_support R h2 m m FullX hFullX.
have hSZero:S=0.
  apply:(@current_compact_top_boundary_unique R h2 m j FullX hFullX S 0
    hCompactS hCompactZero (erefl m)).
  by rewrite hBoundaryS linear0.
have hImageSupport:@current_support R h2 n FullY hFullY m T `<=` f @` FullX.
  move=>y hy;have [x hxy]:=(hRange y).2 (hSupport y hy).
  by exists x.
have hRecover:=@current_flat_lipschitz_section_supported_fixed R h2 m n m
  FullX FullY hFullX hFullY f g hFImage hGImage hFLocal hGLocal
  (fun x (_:FullX x)=>hCancel x) T hFlat hImageSupport.
pose hZeroX:=@flat_current_zero R h2 m m FullX hFullX.
have hCongruence:=@current_flat_lipschitz_pushforward_congruence R h2 m n m
  FullX FullY hFullX hFullY f hFImage hFLocal S 0 hS hZeroX hSZero.
have hZero:=@current_flat_lipschitz_pushforward_zero R h2 m n m
  FullX FullY hFullX hFullY f hFImage hFLocal hZeroX.
exact:eq_trans hRecover (eq_trans hCongruence hZero).
Qed.
