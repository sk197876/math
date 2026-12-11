(** Federer (1969), 4.1.31, p. 391:
    the two original coordinate half-boxes
    are open, convex and connected.
    The middle face separates their
    exact union in W. Reuse
    the earlier open unit cube
    and convex norm-ball laws. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology NormLinearDomainLaws NormAffineDomainDifferentials
  InnerNorm InnerMetric InnerOwnNormTopology InnerConvex NormConvexConnected
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanOpenUnitCube EuclideanCoordinateHalfspaces HomeomorphismUP
  GaussGreenHalfBoxUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [gauss_green_unit_cube_interior]: the
    actual open cube in the
    Gauss–Green argument, 4.1.31,
    p. 391. Its affine
    change to the earlier (0,1)
    cube preserves the original norm
    neighbourhoods. Dimension zero is allowed. *)
Theorem gauss_green_unit_cube_interior (R : realType) n (x : R_n R n) :
  gauss_green_unit_cube x ->
  norm_domain_interior (inner_norm (@euclidean_inner_productP R n))
    (@gauss_green_unit_cube R n) x.
Proof.
move=> hX.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose ones : X := [ffun _=>1].
pose F (y : X) := (2:R)^-1*:y+(2:R)^-1*:ones.
have hF (y:X) i:F y i=(2:R)^-1*y i+(2:R)^-1.
  rewrite /F /ones !ffunE.
  change ((2:R)^-1*y i+(2:R)^-1*1=(2:R)^-1*y i+(2:R)^-1).
  by rewrite mulr1.
have hSet : @gauss_green_unit_cube R n=
    [set y | euclidean_open_unit_cube (F y)].
  apply/seteqP; split=> y hY i.
  - have hBounds : -1<y i<1 by rewrite -ltr_norml; exact: hY i.
    have /andP [hMinus hPlus] := hBounds.
    rewrite hF.
    apply/andP; split; lra.
  - have /andP [hLow hHigh] := hY i.
    rewrite hF in hLow hHigh.
    rewrite ltr_norml; apply/andP; split; lra.
have hAt : [set y | euclidean_open_unit_cube (F y)] x by rewrite -hSet.
have hInterior := @norm_affine_preimage_interior R X NX hNX
  (@euclidean_open_unit_cube R n) (@euclidean_open_unit_cube_interior R n)
  (2:R)^-1 ((2:R)^-1*:ones) x hAt.
rewrite hSet;exact:hInterior.
Qed.

(** Source for [gauss_green_unit_cube_open]: W is
    an actual open neighbourhood of
    its middle face in 4.1.31,
    p. 391. *)
Theorem gauss_green_unit_cube_open (R : realType) n :
  @open (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n))) (@gauss_green_unit_cube R n).
Proof.
rewrite openE=> x hx.
exact: ((@norm_domain_interior_neighbourhood R (R_n R n)
  (inner_norm (@euclidean_inner_productP R n))
  (inner_norm_real_norm (@euclidean_inner_productP R n))
  (@gauss_green_unit_cube R n) x).1 (gauss_green_unit_cube_interior hx)).
Qed.

(** Source for [gauss_green_unit_cube_convex]: the
    connected-half-box step of 4.1.31,
    p. 391, uses convexity
    in every original coordinate. *)
Theorem gauss_green_unit_cube_convex (R : realType) n :
  is_inner_convex (@gauss_green_unit_cube R n).
Proof.
move=> x y hx hy t ht ht1 i.
have hScalar := @norm_open_ball_convex R R^o (fun z=>`|z|)
  (scalar_absolute_value_norm R) 0 1 (x i) (y i).
have hX : `|x i-0|<1 by rewrite subr0; exact: hx i.
have hY : `|y i-0|<1 by rewrite subr0; exact: hy i.
have h := hScalar hX hY t ht ht1.
rewrite !ffunE; by rewrite subr0 in h.
Qed.

Section HalfBoxGeometry.
Variable R : realType.
Variable j : nat.
Local Notation X := (R_n R j.+1).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R j.+1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation W := (@gauss_green_unit_cube R j.+1).
Local Notation Positive := (@gauss_green_positive_half_box R j).
Local Notation Negative := (@gauss_green_negative_half_box R j).
Local Notation Face := (@gauss_green_middle_face R j).

(** Source for [gauss_green_half_boxes_open]: both original
    sides of W are open,
    as used on p. 391
    in 4.1.31. *)
Theorem gauss_green_half_boxes_open : @open XT Positive /\ @open XT Negative.
Proof.
have hHomeo := inner_own_norm_homeomorphism (@euclidean_inner_productP R j.+1).
pose IT:=[the topologicalType of inner_metric_space (@euclidean_inner_productP R j.+1)].
pose idToInner (x:XT):IT:=x.
have hId:continuous idToInner:=homeomorphism_inverse_continuous hHomeo.
have hPos : @open XT [set x : X | 0<x ord0].
  exact:(@open_comp [the topologicalType of XT] IT idToInner [set x:IT|0<x ord0]
    (fun x _=>hId x) (@euclidean_coordinate_upper_halfspace_open R j.+1 ord0 0)).
have hNeg : @open XT [set x : X | x ord0<0].
  exact:(@open_comp [the topologicalType of XT] IT idToInner [set x:IT|x ord0<0]
    (fun x _=>hId x) (@euclidean_coordinate_lower_halfspace_open R j.+1 ord0 0)).
split.
- exact:(@openI [the topologicalType of XT] W [set x:X|0<x ord0]
    (@gauss_green_unit_cube_open R j.+1) hPos).
- exact:(@openI [the topologicalType of XT] W [set x:X|x ord0<0]
    (@gauss_green_unit_cube_open R j.+1) hNeg).
Qed.

(** Source for [gauss_green_positive_blend]: Federer 4.1.31, p. 391.
    Convex combinations preserve positivity. This keeps a segment in either open half-box. *)
Local Lemma gauss_green_positive_blend (a b t : R) :
  0<a -> 0<b -> 0<=t -> t<=1 -> 0<(1-t)*a+t*b.
Proof.
move=> ha hb ht ht1.
case: (eqVneq t 0)=> [->|hT]; first by rewrite subr0 mul1r mul0r addr0.
have hPositive : 0<t by rewrite lt_neqAle eq_sym hT ht.
have hFirst : 0<=(1-t)*a.
  apply: mulr_ge0; first by rewrite subr_ge0.
  exact: ltW ha.
have hSecond : 0<t*b by rewrite mulr_gt0.
have hSum := ler_ltD hFirst hSecond.
by rewrite add0r in hSum.
Qed.

(** Source for [gauss_green_half_boxes_connected]: each side
    of the flattened boundary is
    connected in 4.1.31, p. 391.
    This follows from its original
    convex coordinate inequalities, without
    a side-selection hypothesis. *)
Theorem gauss_green_half_boxes_connected :
  @connected XT Positive /\ @connected XT Negative.
Proof.
have hCube := @gauss_green_unit_cube_convex R j.+1.
have hPositive : is_inner_convex Positive.
  move=> x y [hx hxp] [hy hyp] t ht ht1; split; first exact: hCube x y hx hy t ht ht1.
  change (0<((1-t)*:x+t*:y) ord0);rewrite !ffunE.
  exact:gauss_green_positive_blend hxp hyp ht ht1.
have hNegative : is_inner_convex Negative.
  move=> x y [hx hxn] [hy hyn] t ht ht1; split; first exact: hCube x y hx hy t ht ht1.
  have h := gauss_green_positive_blend (a:= -x ord0) (b:= -y ord0) (t:=t).
  have hNX : 0< -x ord0 by rewrite oppr_gt0.
  have hNY : 0< -y ord0 by rewrite oppr_gt0.
  have hValue := h hNX hNY ht ht1.
  change (((1-t)*:x+t*:y) ord0<0);rewrite !ffunE.
  by rewrite !mulrN -opprD oppr_gt0 in hValue.
split.
- exact: (@norm_inner_convex_connected R X
    (inner_norm (@euclidean_inner_productP R j.+1)) hNX Positive hPositive).
- exact: (@norm_inner_convex_connected R X
    (inner_norm (@euclidean_inner_productP R j.+1)) hNX Negative hNegative).
Qed.

(** Source for [gauss_green_cube_origin]: the chosen
    flattened boundary point is the
    centre of W, 4.1.31,
    p. 391. No point
    of an empty source is selected. *)
Theorem gauss_green_cube_origin : W 0 /\ Face 0.
Proof.
have hCube : W 0.
  by move=>i;change (`|(0:X) i|<1);rewrite ffunE normr0 ltr01.
split; first exact hCube.
split; first exact hCube.
change ((0:X) ord0=0);by rewrite ffunE.
Qed.

(** Source for [gauss_green_half_boxes_cover]: the two
    original sides partition W away
    from its middle face,
    4.1.31, p. 391. *)
Theorem gauss_green_half_boxes_cover :
  W `\` Face= Positive `|` Negative.
Proof.
apply/seteqP; split=> x.
- move=> [hx hFace].
  have hDifferent : x ord0!=0.
    apply/eqP=> hZero; apply: hFace; by split.
  case: (ltgtP (x ord0) 0)=> [hNeg|hPos|hEqual].
  + right; by split.
  + left; by split.
  + by rewrite hEqual eqxx in hDifferent.
- move=> [[hx hp]|[hx hn]].
  + split; first exact hx.
    move=>[_ hZero];change (is_true (0<x ord0)) in hp.
    by rewrite hZero ltxx in hp.
  + split; first exact hx.
    move=>[_ hZero];change (is_true (x ord0<0)) in hn.
    by rewrite hZero ltxx in hn.
Qed.
End HalfBoxGeometry.
