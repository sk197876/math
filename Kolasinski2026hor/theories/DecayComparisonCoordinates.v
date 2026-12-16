(** MK2, Lemma 9.13, orthogonal coordinates for the comparison graph.
    The adapted coordinate map takes the block graph to the
    graph parametrised by the adjoints of the two projections. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerProductLaws InnerNorm HilbertFormCompactness EuclideanBlockCoordinates
  EuclideanBlockLinear EuclideanBlockLinearMaps OrthogonalMaps NormLinearIsometryInverse
  NormRegularity NormDifferentialUP EuclideanHomOperator.
From Federer1959 Require Import ReachDefinition ReachIsometry.
From MK2 Require Import ReachGraphCharts DecayComparisonReach DecayComparisonCurvatureIsometry HeightCurvatureBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonCoordinates.
Variables (R : realType) (k l : nat).
Local Notation E d := (R_n R d).
Local Notation P d := (@euclidean_inner_product R d).
Local Notation hP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (hP d)).
Local Notation hN d := (inner_norm_real_norm (hP d)).
Local Notation X := (E (k+l)).
Local Notation J := (Hom (E k) (E l)).
Local Notation first := (@euclidean_first_block_map R k l).
Local Notation last := (@euclidean_last_block_map R k l).
Variables (p : Hom X (E k)) (q : Hom X (E l)).
Variables (j : Hom (E k) X) (i : Hom (E l) X).
Local Notation F := (hom_comp j first+hom_comp i last).

Lemma mk2_9_13_comparison_coordinate_isometry :
  is_orthogonal_map (P k) (P (k+l)) (hom_as_linear j) ->
  is_orthogonal_map (P l) (P (k+l)) (hom_as_linear i) ->
  (forall x y, P (k+l) (j x) (i y) = 0) ->
  is_orthogonal_map (P (k+l)) (P (k+l)) (hom_as_linear F).
Proof.
move=> is_j is_i orth z w.
rewrite !hom_as_linearE !hom_addE !hom_compE.
have horizontal : P (k+l) (j (first z)) (j (first w)) = P k (first z) (first w) := is_j _ _.
have vertical : P (k+l) (i (last z)) (i (last w)) = P l (last z) (last w) := is_i _ _.
rewrite (bilDl (inner_bilinear (hP (k+l)))) !(bilDr (inner_bilinear (hP (k+l)))).
rewrite horizontal vertical (inner_symmetric (hP (k+l)) (i (last z)) (j (first w))) !orth addr0 add0r.
have split_z x : @euclidean_block_join R k l (first x, last x) = x.
  exact: euclidean_block_splitK.
have split_inner := @euclidean_block_join_inner R k l (first z, last z) (first w, last w).
by rewrite !split_z in split_inner.
Qed.

Lemma mk2_9_13_comparison_coordinate_onto :
  (forall z, z = j (p z)+i (q z)) -> forall z, exists y, F y = z.
Proof.
move=> split_coordinates z.
pose b := @euclidean_block_join R k l (p z, q z).
have at_b : euclidean_block_split b = (p z, q z) := euclidean_block_joinK _.
exists b; rewrite hom_addE !hom_compE.
change (j (euclidean_block_split b).1 + i (euclidean_block_split b).2 = z).
by rewrite at_b /= -split_coordinates.
Qed.

Lemma mk2_9_13_comparison_coordinate_image (f : E k -> E l) :
  F @` ((@mk2_graph_inclusion R k l f) @` setT) = (fun x => j x+i (f x)) @` setT.
Proof.
have graph_F x : F (@mk2_graph_inclusion R k l f x) = j x+i (f x).
  rewrite hom_addE !hom_compE.
  pose b := @euclidean_block_join R k l (x, f x).
  change (j (euclidean_block_split b).1 + i (euclidean_block_split b).2 = j x+i (f x)).
  by rewrite /b euclidean_block_joinK.
apply/seteqP; split.
- move=> _ [_ [x _ <-] <-]; exists x; first exact I.
  exact: esym (graph_F x).
- move=> _ [x _ <-]; exists (@mk2_graph_inclusion R k l f x).
  + by exists x.
  + exact: graph_F x.
Qed.

Theorem mk2_9_13_comparison_reach_curvature (f : E k -> E l) (D : E k -> J)
    (K : E k -> Hom (E k) J) (s : R) :
  is_orthogonal_map (P k) (P (k+l)) (hom_as_linear j) ->
  is_orthogonal_map (P l) (P (k+l)) (hom_as_linear i) ->
  (forall x y, P (k+l) (j x) (i y) = 0) ->
  (forall z, z = j (p z)+i (q z)) ->
  0 < s -> norm_class (hN k) (hN l) setT f 2%N ->
  (forall z, has_norm_differential (N k) (N l) setT f z (D z)) ->
  (forall z, has_norm_differential (N k) (@euclidean_operator_norm R k l) setT D z (K z)) ->
  (forall z u, N l (D z u) <= (1/16)*N k u) ->
  (forall z u w, N l (K z u w) <= (16*s)^-1*(N k u*N k w)) ->
  let M := (fun x => j x+i (f x)) @` setT in
  ((16*s)%:E <= federer1959_reach M)%E /\
  (@mk2_height_curvature_bound R (k+l) k M <= ((16*s)^-1)%:E)%E.
Proof.
move=> is_j is_i orth split_coordinates s0 smooth diff diff_D slope curvature M.
have pair_F := mk2_9_13_comparison_coordinate_isometry is_j is_i orth.
have norm_F : forall x, N (k+l) (F x) = N (k+l) x := orthogonal_map_norm (hP (k+l)) (hP (k+l)) pair_F.
have onto_F := mk2_9_13_comparison_coordinate_onto split_coordinates.
have [G [GF [FG _]]] := @norm_linear_isometry_inverse_exists R X X (N (k+l)) (N (k+l))
  (hN (k+l)) (hN (k+l)) F norm_F onto_F.
have [reach upper] := @mk2_9_13_comparison_reach_block R k l f D K s s0 smooth diff diff_D slope curvature.
have manifold := @mk2_graph_submanifold R k l setT f 2%N smooth.
rewrite /M -mk2_9_13_comparison_coordinate_image; split.
- by rewrite (federer1959_reach_isometry norm_F onto_F).
- exact: (@mk2_9_13_comparison_isometric_curvature_bound R (k+l) k F G GF FG norm_F pair_F _ _ manifold upper).
Qed.

End DecayComparisonCoordinates.
