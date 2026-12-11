(** Giusti (2003), section 10.2, equation (10.20).
    Choose the cutoff in the full cube, including a neighbourhood
    of the flat face. Its restriction to the upper half-space retains
    the inner half-cube and has support in the prescribed larger one. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology num_normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  InnerMetric InnerNorm InnerNormedTopology InnerNormTopologyAdapters HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormClassOneUP NormRegularity NormBoundedLinearTopology Hom SmoothCompactSet
  EuclideanLebesgueDimensions EuclideanLebesgueHaar EuclideanLebesgueBoxes ClosedCoordinateBoxConvex ClosedCoordinateBoxGeometry
  MeasureUP BorelRegularMeasureUP TopologicalBorel.
From Giusti2003 Require Import BoundaryHalfCube BoundaryPatchCutoff BoundaryCutoffPlateau.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHalfCubeCutoff.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation T := (real_norm_metric_space GX).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation half := [set x : E | 0 < x ord0].
Local Notation Leb := (@euclidean_lebesgue_measure R m).

Definition giusti_10_20_full_cube r : set E := [set x | forall i : 'I_m, -r < x i < r].

Lemma giusti_10_20_full_cube_interior r z : giusti_10_20_full_cube r z ->
  norm_domain_interior NX (giusti_10_20_full_cube r) z.
Proof.
pose U := giusti_10_20_full_cube r.
pose W (i : 'I_m) := (fun x : E => (x i : R^o)) @^-1` `](-r),r[.
have hW i : open (W i).
  have hC : continuous (fun x : E => (x i : R^o)) := @euclidean_coordinate_continuous R m i.
  have ho : @open R^o [set t : R^o | t \in `](-r),r[] by apply: interval_open.
  exact: (@continuousP E R^o _).1 hC _ ho.
have eU : U = [set x : E | forall i : 'I_m, W i x].
  apply/seteqP; split=> x hx i; have hi := hx i.
  - change (is_true (x i \in `](-r),r[)); by rewrite in_itv.
  change (is_true (x i \in `](-r),r[)) in hi.
  by rewrite in_itv in hi.
have hU : open U.
  rewrite eU openE=> x hx.
  apply: (@filter_forall E [the finType of 'I_m] W (nbhs x) (nbhs_filter x))=> i.
  have hi := hW i; rewrite openE in hi; exact: hi x (hx i).
move=> hx; apply: (@norm_domain_interior_neighbourhood R X NX GX U z).2.
have hUN : open (U : set T) := (@inner_norm_openP R X _ hX U).1 hU.
exact: open_nbhs_nbhs (conj hUN hx).
Qed.

Lemma giusti_10_20_full_cube_half r : 0 < r ->
  half `&` giusti_10_20_full_cube r = Q r.
Proof.
move=> hr; apply/seteqP; split=> x.
- move=> [hPos hFull] i; have /andP[hl hu] := hFull i.
  apply/andP; split=> //.
  case: (eqVneq i ord0)=> [->|hi]; first exact: hPos.
  exact: hl.
move=> hx; split.
- by have /andP[hl _] := hx ord0; rewrite eqxx in hl.
move=> i; have /andP[hl hu] := hx i.
apply/andP; split=> //.
case: (i == ord0) in hl *=> //.
have hNeg : -r < 0 by rewrite oppr_lt0.
exact: lt_trans hNeg hl.
Qed.

Lemma giusti_10_20_half_cube_measurable r : measure_measurable Leb (Q r).
Proof.
apply: (@borel_regular_borel_measurable R E Leb (@euclidean_lebesgue_is_measure R m)
  (@euclidean_lebesgue_borel_regular R m)).
exact: open_borel_set (@giusti_10_7_half_cube_open R n r).
Qed.

Theorem giusti_10_20_half_cube_cutoff_with_full_support s r : 0 < s -> s < r ->
  exists (eta : X -> R^o) (J : X -> Hom X R^o) (K : set E) (L : R),
    norm_class_all_orders GX GS setT eta /\ is_norm_class_one_field NX (fun z : R^o => `|z|) setT eta J /\
    compact K /\ K `<=` giusti_10_20_full_cube r /\
    (forall x, Q s x -> eta x = 1 /\ J x=0) /\
    (forall x, ~ K x -> eta x=0 /\ J x=0) /\
    (forall x, `|eta x| <= 1) /\ 0 <= L /\ (forall x y, `|J x y| <= L*NX y).
Proof.
move=> hs hr.
pose U := giusti_10_20_full_cube r.
have hUi := @giusti_10_20_full_cube_interior r.
pose a : X := [ffun _ : 'I_m => -s].
pose b : X := [ffun _ : 'I_m => s].
pose C := @closed_coordinate_box R m a b.
have hCU : C `<=` U.
  move=> x hx i; have h := hx i.
  rewrite /a /b !ffunE in h; have /andP[hl hu] := h.
  apply/andP; split; last exact: le_lt_trans hu hr.
  have hNeg : -r < -s by rewrite ltrN2.
  exact: lt_le_trans hNeg hl.
pose A := @Build_smooth_compact_set R X NX GX U C hCU (@closed_coordinate_box_norm_compact R m a b).
have [eta [J [K [V [L [hInf [hEta [hK [hKU [hV [hCV [hOne [hRange [hOff [hL hJ]]]]]]]]]]]]]]] :=
  @giusti_10_3_patch_cutoff R m U hUi A.
have hJ0 := @giusti_10_3_cutoff_plateau_differential_zero R m eta J V hEta hV hOne.
exists eta,J,K,L; split; first exact hInf.
split; first exact hEta.
split; first exact hK.
split; first exact hKU.
split.
- move=> x hx.
  have hC : C x.
    move=> i; rewrite /a /b !ffunE; have /andP[hl hu] := hx i.
    apply/andP; split; last exact: ltW hu.
    case: (i == ord0) in hl *; last exact: ltW hl.
    have hNeg : -s <= 0 by rewrite oppr_le0 ltW.
    exact: le_trans hNeg (ltW hl).
  exact: (conj (@hOne x (@hCV x hC)) (@hJ0 x (@hCV x hC))).
split; first exact hOff.
split; last by split.
by move=> x; have /andP[h0 h1] := hRange x; rewrite ger0_norm.
Qed.

Theorem giusti_10_20_half_cube_cutoff s r : 0 < s -> s < r ->
  exists (eta : X -> R^o) (J : X -> Hom X R^o) (K : set E) (L : R),
    norm_class_all_orders GX GS setT eta /\ is_norm_class_one_field NX (fun z : R^o => `|z|) setT eta J /\
    compact K /\ K `&` half `<=` Q r /\
    (forall x, Q s x -> eta x = 1 /\ J x=0) /\
    (forall x, ~ K x -> eta x=0) /\
    (forall x, `|eta x| <= 1) /\ 0 <= L /\ (forall x y, `|J x y| <= L*NX y).
Proof.
move=> hs hr.
have hR : 0 < r := lt_trans hs hr.
have [eta [J [K [L [hInf [hOne [hK [hKU [hV [hOff [hEta [hL hJ]]]]]]]]]]]] :=
  @giusti_10_20_half_cube_cutoff_with_full_support s r hs hr.
exists eta,J,K,L; split; first exact hInf.
split; first exact hOne.
split; first exact hK.
split.
- move=> x [hx hPos].
  rewrite -(giusti_10_20_full_cube_half hR).
  exact (conj hPos (@hKU x hx)).
split=> //; split; first by move=> x hx; exact: (hOff x hx).1.
by split=> //; split.
Qed.
End BoundaryHalfCubeCutoff.
