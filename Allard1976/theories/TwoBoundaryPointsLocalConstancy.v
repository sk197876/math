(** Allard and Almgren (1976), proof of 3(1), p. 89. On a
    convex open region disjoint from the boundary, a varifold
    carried by a line with its tangent is a constant multiple
    of length on that line. Recenter to apply the tangential
    test constancy theorem. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerConvex
  Hom NormMetric HausdorffMeasure
  HausdorffIsometricBijection HomeomorphismUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasurePushforward.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional
  AllardFlatStationaryConstancy AllardFlatCoordinatesMeasure AllardRadialTranslation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TwoBoundaryPointsLocalConstancy.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n 1).
Local Notation pi := (@grassmann_bundle_point R n 1).
Local Notation H := (@hausdorff_measure R X 1).
Variables (T : projection_grassmann R n 1) (V : set GB -> \bar R) (a : X).
Local Notation P := (set_val T : Hom E E).
Local Notation L := [set x : X | P (x-a) = x-a].
Local Notation L0 := [set x : X | P x = x].

Theorem allard_almgren_3_1_constancy_on_convex_patch (G : set X) :
  is_varifold V -> open G -> is_inner_convex G -> G a -> is_stationary_in V G ->
  measure_almost_everywhere V [set z : GB | L z.1 /\ z.2 = T] ->
  exists c : R, 0 <= c /\ forall A : set X, A `<=` G ->
    varifold_weight V A = (c%:E * H (L `&` A))%E.
Proof.
move=> is_V open_G convex_G in_G stationary concentrated.
pose f := @allard_point_shift R n a.
pose g (y : X) : X := y+a.
pose fG := @allard_bundle_shift R n 1 a.
pose W := @allard_centred_varifold R n 1 a V.
pose D := f @` G.
have inv_l : cancel f g := @allard_point_shiftK R n a.
have inv_r : cancel g f := @allard_point_unshiftK R n a.
have distance := @allard_point_shift_distance R n a.
have is_W := @allard_centred_varifold_is_varifold R n 1 a V is_V.
have homeomorphism := @allard_point_shift_homeomorphism R n a.
have open_map := homeomorphism_with_inverse_open_map homeomorphism.
have open_D : open D := open_map G open_G.
have preimage A : f @^-1` (f @` A) = A.
  apply/seteqP; split=> x; last by move=> Ax; exists x.
  move=> [y Ay equal].
  have -> : x = y := can_inj inv_l (esym equal).
  exact: Ay.
have coordinate x : L0 (f x) <-> L x by [].
have convex_D : is_inner_convex D.
  move=> x y [u Gu <-] [v Gv <-] t t0 t1.
  exists ((1-t)*:u+t*:v); first exact: (convex_G u v Gu Gv t t0 t1).
  rewrite /f /allard_point_shift !scalerBr addrACA -opprD -scalerDl subrK scale1r.
  by [].
have origin_D : D (0:X).
  by exists a=> //; rewrite /f /allard_point_shift subrr.
have stationary_W : is_stationary_in W D.
  by rewrite /is_stationary_in /W (@allard_centred_total_variation R n 1 a V is_V)
    /measure_pushforward -/f preimage.
have carried : measure_almost_everywhere (varifold_weight W) L0.
  rewrite /W (@allard_centred_varifold_weight R n 1 a V) /measure_pushforward.
  change (measure_almost_everywhere V [set z : GB | L z.1]).
  by apply: (measure_almost_everywhere_mono (varifold_measure is_V) _ concentrated)=> z [on_line _].
have plane : measure_almost_everywhere_on W (pi @^-1` D) [set z : GB | z.2 = T].
  rewrite /measure_almost_everywhere_on /W /allard_centred_varifold /measure_pushforward -/fG.
  apply: (measure_null_subset (varifold_measure is_V) _ concentrated).
  by move=> z [_ different] [_ same]; exact: different same.
have [c [nonnegative constant]] := @allard_4_6_3_linear_stationary_weight R n 1 T W D
  is_W open_D convex_D origin_D stationary_W carried plane (@allard_flat_coordinate_lebesgue_radon R 1).
exists c; split=> // A A_G.
have image_A : f @` A `<=` D by move=> _ [y Ay <-]; exists y=> //; exact: A_G.
have value := constant (f @` A) image_A.
rewrite /W (@allard_centred_varifold_weight R n 1 a V) /measure_pushforward -/f preimage in value.
have ellipse : L0 `&` (f @` A) = f @` (L `&` A).
  apply/seteqP; split=> w.
  - move=> [on_plane [x Ax equal]]; subst w.
    have in_part : (L `&` A) x := conj ((coordinate x).1 on_plane) Ax.
    by exists x.
  - move=> [x [on_plane Ax] <-]; split; first exact: (coordinate x).2 on_plane.
    by exists x.
by rewrite ellipse (@hausdorff_bijective_isometry_invariance R X X f g inv_l inv_r distance) in value.
Qed.

End TwoBoundaryPointsLocalConstancy.
