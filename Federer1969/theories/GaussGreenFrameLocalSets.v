(** Federer (1969), 4.5.6, pp. 478–479. The change to
    orthogonal coordinates identifies the selected ball, plane,
    and both halfspaces with the exact half-box computation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric FiniteCoordinates
  EuclideanCoordinateMetric BilinearNegation OrthogonalMaps
  GaussGreenHalfBoxUP GaussGreenExteriorNormal
  GaussGreenTangentPlaneCoordinates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenFrameLocalSets.
Variable R : realType.
Variable j : nat.
Local Notation n := (j.+1).
Local Notation X := (R_n R n).
Local Notation hInner := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hInner).
Local Notation ip := (@euclidean_inner_product R n).
Local Notation C := (@gauss_green_unit_cube R n).
Local Notation e0 := (@coordinate_basis R n ord0).
Variables q g : {linear X -> X}.
Hypothesis (hQ : is_orthogonal_map ip ip q) (hGQ : cancel q g) (hQG : cancel g
  q).
Local Notation V := [set x : X | C (g x)].
Local Notation P := [set x : X | (g x) ord0 = 0].
Local Notation J u := (@gauss_green_interior_halfspace R n 0 u).

(** Source for [gauss_green_frame_ball_inside]: the original
    unit ball is contained in the rotated coordinate cube of
    the halfspace calculation in Federer 4.5.6. *)
Lemma gauss_green_frame_ball_inside : [set x : X | N (x-0) < 1] `<=` V.
Proof.
move=> x hx i.
have hN : N (g x) = N x.
  by rewrite -{2}(hQG x) (orthogonal_map_norm hInner hInner hQ).
apply: le_lt_trans (@euclidean_coordinate_norm_bound R n i (g x)) _.
by rewrite hN -[x in N x]subr0.
Qed.

(** Source for [gauss_green_rotated_middle_face]: the Hausdorff
    carrier on the rotated cube in the proof of 4.5.6 is exactly
    the image of the middle face in the half-box theorem. *)
Lemma gauss_green_rotated_middle_face :
  P `&` V = q @` (@gauss_green_middle_face R j).
Proof.
apply/seteqP; split=> x.
- move=> [hx hCube]; exists (g x); [exact: conj hCube hx|exact: hQG x].
by move=> [y [hy hc] <-]; rewrite /P /V /= hGQ; split.
Qed.

(** Source for [gauss_green_rotated_negative_phase]: the inside
    halfspace of the first frame vector agrees on the rotated
    cube with the image of the original negative half-box. *)
Lemma gauss_green_rotated_negative_phase :
  forall x, V x -> (J (q e0) x <-> (q @` (@gauss_green_negative_half_box R j))
    x).
Proof.
have [_ hDot] := @gauss_green_tangent_frame_normal R j q g hQ hQG.
move=> x hx; split.
- rewrite /gauss_green_interior_halfspace /= subr0 hDot=> hX.
  by exists (g x); [split|exact: hQG x].
move=> [z [_ hZ] <-].
by rewrite /gauss_green_interior_halfspace /= subr0 hDot hGQ.
Qed.

(** Source for [gauss_green_rotated_positive_phase]: reversing
    the outside normal selects the positive half-box in the
    orthogonal frame, as used in Federer 4.5.6. *)
Lemma gauss_green_rotated_positive_phase :
  forall x, V x -> (J (- q e0) x <-> (q @` (@gauss_green_positive_half_box R j))
    x).
Proof.
have [_ hDot] := @gauss_green_tangent_frame_normal R j q g hQ hQG.
move=> x hx; split.
- rewrite /gauss_green_interior_halfspace /= subr0
    (bilNr (@euclidean_inner_bilinear R n)) hDot oppr_lt0=> hX.
  by exists (g x); [split|exact: hQG x].
move=> [z [_ hZ] <-].
by rewrite /gauss_green_interior_halfspace /= subr0
  (bilNr (@euclidean_inner_bilinear R n)) hDot hGQ oppr_lt0.
Qed.
End GaussGreenFrameLocalSets.
