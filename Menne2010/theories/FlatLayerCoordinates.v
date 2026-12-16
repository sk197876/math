(** Menne (2010), 3.1, p. 379.
    Orthogonal product coordinates align the first
    factor with the fixed tangent plane and the second
    with its perpendicular space. The horizontal
    coordinate vectors are available as stationary
    test directions in the original ambient space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  InnerMetric InnerNorm HilbertFormCompactness Hom InnerProductUP Bilinear
  OrthogonalMaps Adjoint AdjointLaws AdjointCriteria
  CoordinateProjection EuclideanFrameComplementExistence EuclideanFrameComplementUP EuclideanRectangularAdjoint
  OrthogonalProjectionChart OrthogonalProjectionChartUP OrthogonalProjectionChartLaws
  EuclideanBlockLinearMaps EuclideanBlockProjection EuclideanBlockCoordinates.
From Allard Require Import AllardGrassmann AllardProjectionFormula.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatLayerCoordinates.
Variables (R : realType) (k l : nat).
Local Notation E n := (R_n R n).
Local Notation P n := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space (P (k+l))).
Local Notation Y := (inner_metric_space (P k)).
Local Notation PX := (@euclidean_first_block_map R k l).
Local Notation QX := (@euclidean_last_block_map R k l).
Local Notation IY := (@euclidean_first_injection_map R k l).
Variable T : projection_grassmann R (k+l) k.
Local Notation L := (set_val T : Hom (E (k+l)) (E (k+l))).

Theorem menne_flat_layer_coordinates :
  exists F G : Hom (E (k+l)) (E (k+l)),
    [ /\ cancel F G, cancel G F,
      (forall x u : X, mdist (F x : X) (F u) = mdist x u),
      (forall x : X, QX (F x) = 0 <-> L x = x) &
      forall y : Y, (PX (F (G (IY y))) = y) /\ L (G (IY y)) = G (IY y) ].
Proof.
have [u [j [_ _ orthogonal_j _ [factor fixed]]]] :=
  orthogonal_projector_frame_map (projection_grassmannP T).
pose a := euclidean_rectangular_adjoint (hom_of_linear j).
have a_j : cancel j a.
  exact: (orthogonal_iff_adjoint_left_inverse (P k)
    (euclidean_rectangular_adjoint_pairing (hom_of_linear j))).1 orthogonal_j.
have h := @euclidean_frame_complement_exists R k (k+l) (hom_of_linear j) (leq_addr l k) orthogonal_j.
move: h; rewrite addKn=> [[w [b complement]]].
pose q := euclidean_rectangular_adjoint w.
have q_chart : O_star (hom_as_linear q).
  exists (hom_as_linear w); split; first exact: frame_complement_orthogonal complement.
  exact: euclidean_rectangular_adjoint_pairing.
pose C := @orthogonal_projection_chart R k l (hom_as_linear q) q_chart.
have chart := @orthogonal_projection_chart_specification R k l (hom_as_linear q) q_chart.
pose F := hom_of_linear C.1.
pose G := hom_of_linear C.2.
have FG : cancel F G := projection_chart_forward_inverse_law chart.
have GF : cancel G F := projection_chart_backward_inverse_law chart.
have orthogonal_F : is_orthogonal_map (@euclidean_inner_product R (k+l))
    (@euclidean_inner_product R (k+l)) F := projection_chart_orthogonal_law chart.
have qE x : QX (F x) = q x := projection_chart_coordinate_law chart x.
have qa y : q (w y) = y.
  exact: (orthogonal_iff_adjoint_left_inverse (P l)
    (euclidean_rectangular_adjoint_pairing w)).1 (frame_complement_orthogonal complement) y.
have qj y : q (j y) = 0.
  apply: (inner_vectors_ext (P l))=> v.
  have pair : euclidean_inner_product v (q (j y)) =
      euclidean_inner_product y (euclidean_rectangular_adjoint (hom_of_linear j) (w v)).
    rewrite /q (euclidean_rectangular_adjoint_pairing w v (j y)).
    rewrite (euclidean_rectangular_adjoint_pairing (hom_of_linear j) y (w v)).
    exact: (inner_symmetric (P (k+l)) (w v) (j y)).
  change (euclidean_inner_product v (q (j y)) = euclidean_inner_product v 0).
  rewrite pair (frame_complement_normal complement v).
  by rewrite (bil0r (inner_bilinear (P k))) (bil0r (inner_bilinear (P l))).
have kernel x : q x = 0 <-> L x = x.
  split; last by move=> fixed_x; have eq_q := congr1 (fun z => q z) fixed_x; rewrite factor qj in eq_q; symmetry.
  move=> zero.
  have aw : euclidean_rectangular_adjoint (hom_of_linear j) (x-j (a x)) = 0.
    change (hom_as_linear a (x-j (a x)) = 0).
    rewrite linearB.
    change (a x-a (j (a x)) = 0).
    by rewrite a_j subrr.
  have term := frame_complement_range complement aw.
  have qb : q (x-j (a x)) = 0.
    change (hom_as_linear q (x-j (a x)) = 0).
    rewrite linearB.
    change (q x-q (j (a x)) = 0).
    by rewrite zero qj subrr.
  have zero_b : b (x-j (a x)) = 0 by rewrite -(qa (b (x-j (a x)))) term.
  have eq_x : x-j (a x) = 0 by rewrite -term zero_b; exact: linear0.
  have x_value : x = j (a x) by apply/eqP; rewrite -subr_eq0 eq_x.
  have on_plane := fixed (a x).
  by rewrite -x_value in on_plane.
exists F, G; split; [exact FG | exact GF | | |].
- move=> x v; rewrite !inner_metric_distanceE.
  change (inner_norm (P (k+l)) (hom_as_linear F x-hom_as_linear F v) = inner_norm (P (k+l)) (x-v)).
  rewrite -linearB.
  exact: (@orthogonal_map_norm R X X _ _ (P (k+l)) (P (k+l)) F orthogonal_F (x-v)).
- by move=> x; rewrite qE; exact: kernel.
- move=> y; split.
  + by rewrite GF; exact: euclidean_first_block_injectionK.
  + apply: (proj1 (kernel (G (IY y)))).
    rewrite -qE GF.
    exact: euclidean_last_block_first_injection.
Qed.

End FlatLayerCoordinates.
