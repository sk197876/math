(** Federer (1969), 4.1.31, p. 391:
    an original open set with the
    flattened middle face as its
    boundary contains at least one
    whole half-box. Once the
    actual nonzero boundary current excludes
    both sides, the other half-box
    lies outside A. No side
    is selected in advance. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm NormMetric HilbertFormCompactness ConnectedRegionOpenBoundary
  GaussGreenHalfBoxUP GaussGreenHalfBoxGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HalfBoxSides.
Variable R : realType.
Variable j : nat.
Local Notation X := (R_n R j.+1).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R j.+1))).
Local Notation W := (@gauss_green_unit_cube R j.+1).
Local Notation Positive := (@gauss_green_positive_half_box R j).
Local Notation Negative := (@gauss_green_negative_half_box R j).
Local Notation Face := (@gauss_green_middle_face R j).
Variables A B : set X.
Hypothesis hOpen : @open XT A.
Hypothesis hBoundary : B=(@closure XT A `\` A).
Hypothesis hPlane : B `&` W=Face.

(** Source for [gauss_green_half_box_boundary_dichotomy]:
    membership in A is constant
    on each of the two
    connected sides of the flattened
    boundary in 4.1.31, p. 391.
    The conclusion retains the stronger
    outside-closure alternative before the final
    current-support argument. *)
Theorem gauss_green_half_box_boundary_dichotomy :
  (Positive `<=` A \/ Positive `<=` (~` @closure XT A)) /\
  (Negative `<=` A \/ Negative `<=` (~` @closure XT A)).
Proof.
have hConnected := gauss_green_half_boxes_connected R j.
split.
- apply: (@connected_region_open_boundary_dichotomy XT A Positive hOpen hConnected.1).
  move=> x [hx hp] hB.
  have hBX : B x by rewrite hBoundary.
  have hFace : Face x by rewrite -hPlane; split.
  change (is_true (0<x ord0)) in hp; by rewrite hFace.2 ltxx in hp.
- apply: (@connected_region_open_boundary_dichotomy XT A Negative hOpen hConnected.2).
  move=> x [hx hn] hB.
  have hBX : B x by rewrite hBoundary.
  have hFace : Face x by rewrite -hPlane; split.
  change (is_true (x ord0<0)) in hn; by rewrite hFace.2 ltxx in hn.
Qed.

(** Source for [gauss_green_at_least_one_half_box]:
    the original sentence that A
    contains at least one of
    W+ and W-, 4.1.31,
    p. 391. Closure of
    A at the middle face
    supplies an actual nearby A
    point; no nonempty-side premise is added. *)
Theorem gauss_green_at_least_one_half_box :
  Positive `<=` A \/ Negative `<=` A.
Proof.
have hOrigin := gauss_green_cube_origin R j.
have hBOrigin : B 0.
  have h := hOrigin.2; rewrite -hPlane in h; exact h.1.
have hClosure : @closure XT A 0.
  rewrite hBoundary in hBOrigin; exact hBOrigin.1.
have hNeighbourhood : nbhs (0 : XT) W.
  exact: open_nbhs_nbhs (conj (@gauss_green_unit_cube_open R j.+1) hOrigin.1).
have [x [hAX hWX]] := hClosure W hNeighbourhood.
have hNotFace : ~Face x.
  move=> hFace; rewrite -hPlane in hFace.
  have hBPoint := hFace.1; rewrite hBoundary in hBPoint.
  exact: hBPoint.2 hAX.
have hSides := gauss_green_half_box_boundary_dichotomy.
have hSide : Positive x \/ Negative x.
  change ((Positive `|` Negative) x).
  rewrite -gauss_green_half_boxes_cover; by split.
case: hSide=> hX.
- case: hSides.1=> hInside; first by left.
  exfalso; apply: (@hInside x hX); exact: subset_closure hAX.
- case: hSides.2=> hInside; first by right.
  exfalso; apply: (@hInside x hX); exact: subset_closure hAX.
Qed.

(** Source for [gauss_green_opposite_half_boxes]:
    exactly one side lies in
    A after the actual boundary
    support argument excludes both,
    4.1.31, p. 391.
    The displayed exclusion is an
    intermediate implication, proved from the
    original current in a separate lemma. *)
Theorem gauss_green_opposite_half_boxes :
  ~(Positive `<=` A /\ Negative `<=` A) ->
  (Positive `<=` A /\ Negative `<=` (~` A)) \/
  (Negative `<=` A /\ Positive `<=` (~` A)).
Proof.
move=> hNotBoth.
have hSides := gauss_green_half_box_boundary_dichotomy.
case: gauss_green_at_least_one_half_box=> hInside.
- left; split; first exact hInside.
  case: hSides.2=> hOther.
  + exfalso; exact: hNotBoth (conj hInside hOther).
  + move=> x hX hAX; apply: (@hOther x hX); exact: subset_closure hAX.
- right; split; first exact hInside.
  case: hSides.1=> hOther.
  + exfalso; exact: hNotBoth (conj hOther hInside).
  + move=> x hX hAX; apply: (@hOther x hX); exact: subset_closure hAX.
Qed.
End HalfBoxSides.
