(** Federer (1969), 4.1.31, p.390:
    the first-coordinate image of the printed
    current is zero. Push forward its
    actual negative product primitive, commute its
    boundary, and use D2(R1)=0. No
    flatness or mass premise is used. *)
From mathcomp Require Import all_boot all_order all_algebra reals topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanBlockLinearMaps CurrentSpaces
  CurrentBoundary CurrentAboveDimension CurrentCompactBoundarySmooth
  CurrentCompactPushforwardAlgebra CurrentCompactElementaryPushforwards CurrentSupportNegate
  CurrentJoinDomain CurrentJoinSourceCompact CurrentAmbientCartesianProduct PointOneCurrent
  PlanarNonflatGeometry PlanarNonflatCurrentUP PlanarNonflatProductFormula
  PlanarNonflatCurrentSupport PlanarNonflatSectionMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Section PlanarNonflatCurrentProjection.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation Full := (fun d => fun _ : R_n R d => True).
Local Notation hFull := (fun d (x : R_n R d) (_ : True) => norm_full_domain_interior
  (inner_norm (@euclidean_inner_productP R d)) x).
Local Notation Project := (@euclidean_first_block_map R 1%N 1%N).
Local Notation hImage := (fun (x : R_n R 2%N) (_ : True) => Logic.I).
Local Notation hSmooth := (@planar_nonflat_projection_smooth R).
Local Notation P := (@current_ambient_cartesian_product R h2 1%N 1%N 1%N 1%N
  (@current_join_time_segment R h2) (@point_one_current R h2)).
Local Notation Compact := (fun j (T : @current_space R h2 2%N (Full 2%N) (hFull 2%N) j) =>
  @compact (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R 2%N)))
    (@current_support R h2 2%N (Full 2%N) (hFull 2%N) j T)).
Local Notation Push := (fun j => @current_compact_map_pushforward R h2 2%N 1%N
  (Full 2%N) (Full 1%N) (hFull 2%N) (hFull 1%N) Project hImage hSmooth j).

(** Source for [planar_nonflat_current_projection_zero]:
    every compactness witness yields the same
    zero original smooth projection of the
    independently specified planar current.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_current_projection_zero
    (T : @current_space R h2 2%N (Full 2%N) (hFull 2%N) 1%N)
    (hT : @is_planar_nonflat_current R h2 T) (hCompact : Compact 1%N T) :
  Push 1%N T hCompact=0.
Proof.
pose A := -P.
have hA : Compact 2%N A.
  rewrite /A current_support_negate.
  exact: (@current_ambient_cartesian_product_compact R h2 1%N 1%N 1%N 1%N
    (@current_join_time_segment R h2) (@point_one_current R h2)
    (@current_join_time_segment_compact R h2) (@point_one_current_compact R h2)).
pose B := @current_boundary R h2 2%N 1%N (Full 2%N) (hFull 2%N) A.
have hB : Compact 1%N B := @current_compact_boundary_compact R h2 2%N 1%N
  (Full 2%N) (hFull 2%N) A hA.
have hBT : B=T.
  rewrite /B /A (linearN (hom_as_linear
    (@current_boundary R h2 2%N 1%N (Full 2%N) (hFull 2%N))) P).
  exact: (esym (@planar_nonflat_current_product_boundary R h2 T hT)).
have hEqual := @current_compact_map_pushforward_congruence R h2 2%N 1%N
  (Full 2%N) (Full 1%N) (hFull 2%N) (hFull 1%N) Project hImage hSmooth
  1%N B T hB hCompact hBT.
have hBoundary := @current_compact_map_boundary_image R h2 2%N 1%N
  (Full 2%N) (Full 1%N) (hFull 2%N) (hFull 1%N) Project hImage hSmooth
  1%N A hA hB.
have hAbove := @current_above_dimension R h2 1%N 2%N (erefl true)
  (Full 1%N) (hFull 1%N) (Push 2%N A hA).
apply: (eq_trans (esym hEqual)).
by rewrite -hBoundary hAbove (lin0 (hom_linear (@current_boundary R h2 1%N 1%N
  (Full 1%N) (hFull 1%N)))).
Qed.
End PlanarNonflatCurrentProjection.
