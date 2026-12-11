(** Federer (1969), 4.1.29, p. 386, compact-subset example:
    an original polyhedral approximation whose image lies in a totally
    disconnected target has zero positive-dimensional image. Use connected
    vertex hulls, the literal image-support law of 4.1.14 and the
    point-support theorem of 4.1.15. Original integer combinations use
    the proved generated-subgroup laws of 4.1.22 and 4.1.24. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import ModuleQuotient Hom TopologicalGroupUP
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerConvex NormConvexConnected ConvexHull LipschitzUP SmoothCompactSet
  CurrentSpaces CurrentSupportGeometry CurrentOpenRestriction
  CurrentOpenRestrictionSupport OrientedSimplexCurrentSealed
  PolyhedralCurrentGenerators OrientedSimplexHullSupport
  PolyhedralCurrentAlgebra PolyhedralCurrentFlat FlatCurrentsUP
  CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CurrentFlatPointSupport
  GeneratedAdditiveSubgroupUP FlatCurrentImageSubgroup
  TotallyDisconnectedLipschitzImages.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DisconnectedPolyhedralImages.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables d n j : nat.
Local Notation X := (R_n R d).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation MX := (real_norm_metric_space hNX).
Local Notation MY := (real_norm_metric_space hNY).
Variables (Z : set X) (U : set Y).
Hypothesis hZ : forall x, Z x -> norm_domain_interior NX Z x.
Hypothesis hU : forall y, U y -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U y.
Variable C : smooth_compact_set hNX Z.
Variable K : set Y.
Hypothesis hDisconnected : @totally_disconnected MY K.
Variable f : X -> Y.
Hypothesis hImage : forall x, Z x -> U (f x).
Hypothesis hLocal : @is_locally_metric_lipschitz R MX MY Z f.
Hypothesis hCK : forall x, smooth_compact_carrier C x -> K (f x).
Local Notation Source := (@current_space R h2 d Z hZ j.+1).
Local Notation Target := (@current_space R h2 n U hU j.+1).
Local Notation Flat := (@is_flat_current R h2 d j.+1 Z hZ).
Local Notation Push := (@CurrentFlatLipschitzPushforward.value
  R h2 d n j.+1 Z U hZ hU f hImage hLocal).

(** Source for [simplex_disconnected_lipschitz_image_zero]: the
    connected-hull step in the last example of 4.1.29, p. 386.
    The map need take only the original compact C into K; its
    values outside C are constrained solely by the original U-image
    hypothesis. Positive degree is retained even above either ambient
    dimension. Flat evidence only types the existing sealed image. *)
Theorem simplex_disconnected_lipschitz_image_zero
    (v : 'I_(j.+2) -> X)
    (hHull : @polyhedral_simplex_vertex_hull R d j.+1 v `<=`
      smooth_compact_carrier C)
    (hFlat : Flat (@open_oriented_simplex_current R h2 d j.+1 Z hZ v)) :
  Push (@open_oriented_simplex_current R h2 d j.+1 Z hZ v) hFlat = 0.
Proof.
pose H := @polyhedral_simplex_vertex_hull R d j.+1 v.
pose S := @open_oriented_simplex_current R h2 d j.+1 Z hZ v.
pose Q := Push S hFlat.
pose u := f (v ord0).
have hVertex : H (v ord0).
  apply: convex_hull_includes; exists ord0; reflexivity.
have hHZ : H `<=` Z.
  move=> x hx; exact: smooth_compact_in_domain C x (hHull x hx).
have hConnected : @connected MX H.
  apply: (@norm_inner_convex_connected R X NX hNX H).
  exact: convex_hull_convex.
have hHK : forall x, H x -> K (f x).
  move=> x hx; exact: hCK x (hHull x hx).
have hConstant : forall x, H x -> f x = u.
  move=> x hx.
  exact: (@metric_local_lipschitz_disconnected_image_constant
    R MX MY Z H K f hHZ hLocal hConnected hDisconnected hHK
    x (v ord0) hx hVertex).
have hSourceSupport : @current_support R h2 d Z hZ j.+1 S `<=` H.
  pose Full := fun _ : X => True.
  pose hFull := fun (x : X) (_ : True) => norm_full_domain_interior NX x.
  move=> x hx.
  apply: (@oriented_simplex_current_hull_support R h2 d j.+1 v x).
  exact: (@current_open_restriction_support_subset R h2 d j.+1
    Z Full hZ hFull (fun _ _ => Logic.I)
    (@OrientedSimplexCurrent.value R h2 d j.+1 v) x hx).
have hPoint : U u := @hImage (v ord0) (@hHZ (v ord0) hVertex).
have hQFlat : @is_flat_current R h2 n j.+1 U hU Q :=
  (@CurrentFlatLipschitzPushforward.laws R h2 d n j.+1
    Z U hZ hU f hImage hLocal S hFlat).1.
have hSupport : forall y, @current_support R h2 n U hU j.+1 Q y -> y = u.
  move=> y hy.
  have [x hx <-] := @current_flat_lipschitz_pushforward_support
    R h2 d n j.+1 Z U hZ hU f hImage hLocal S hFlat y hy.
  exact: (@hConstant x (@hSourceSupport x hx)).
exact: (@current_flat_positive_point_support_zero
  R h2 n j U hU u hPoint Q hQFlat hSupport).
Qed.

(** Source for [polyhedral_disconnected_lipschitz_image_zero]:
    all original integral combinations of such simplexes have zero image,
    supporting the fixed-K failure in 4.1.29, p. 386.
    Source polyhedral membership supplies flatness; the theorem retains
    every proof witness for the existing actual pushforward. *)
Theorem polyhedral_disconnected_lipschitz_image_zero
    (P : Source)
    (hP : @integral_polyhedral_current_class R h2 d j.+1 Z hZ C P)
    (hFlat : Flat P) : Push P hFlat = 0.
Proof.
pose H : set Target := [set Q | Q = 0].
have hH : is_subgroup (fun A B : Target => A+B) (fun A => -A) 0 H.
  constructor; first by [].
  - by move=> A B -> ->; rewrite addr0.
  - by move=> A ->; rewrite oppr0.
pose Good : set Source := [set T | exists hT : Flat T, Push T hT = 0].
have hGood : is_subgroup (fun A B : Source => A+B) (fun A => -A) 0 Good.
  exact: (@flat_current_image_subgroup R h2 d n j.+1 Z U hZ hU
    f hImage hLocal H hH).
have hGenerators : @polyhedral_simplex_generators R h2 d j.+1 Z hZ C
    `<=` Good.
  move=> T [v [hHull <-]].
  pose S := @open_oriented_simplex_current R h2 d j.+1 Z hZ v.
  have hPoly := @integral_polyhedral_current_generator
    R h2 d j.+1 Z hZ C v hHull.
  pose hSFlat : Flat S := ex_intro _ C
    (@integral_polyhedral_current_flat_supported R h2 d j.+1 Z hZ C S hPoly).
  exists hSFlat.
  exact: (@simplex_disconnected_lipschitz_image_zero v hHull hSFlat).
have [hWitness hZero] := @generated_additive_subgroup_least Source
  (@polyhedral_simplex_generators R h2 d j.+1 Z hZ C)
  (@integral_polyhedral_current_class R h2 d j.+1 Z hZ C)
  (@integral_polyhedral_current_class_laws R h2 d j.+1 Z hZ C)
  Good hGood hGenerators P hP.
have hSame := @current_flat_lipschitz_pushforward_proof_independent
  R h2 d n j.+1 Z U hZ hU f hImage hLocal P hWitness hFlat.
by rewrite -hSame.
Qed.
End DisconnectedPolyhedralImages.
