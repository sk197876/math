(** Kolasiński, Lemma 9.3. Apply Allard 8.9(5) to the
    differential graphs of a sheet and the smooth comparison
    map over the same base plane. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  OrthogonalMaps FiniteCoordinates HomSpaceTopology EuclideanHomOperator EuclideanRectangularAdjoint InnerNormInequalities.
From Allard Require Import AllardGrassmann AllardGraphProjectionBounds.
From Menne2010 Require Import AffineMetricSlope AffineMatchingSlope.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame DecayComparisonPlaneGap.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonSheetSlope.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GA := (projection_grassmann R n k).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation slope := (@euclidean_operator_norm R k l).
Local Notation project S := (set_val (S : GA) : Hom (E n) (E n)).
Variables (T : GA) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation graph D := (j+hom_comp i D).
Local Notation lift D := (hom_comp i (hom_comp D p)).

Theorem mk2_9_3_comparison_sheet_slope (S P : GA) (D G : Hom (E k) (E l)) :
  mk2_8_2_projections T p q ->
  (forall z, project S z = z <-> range (graph D) z) ->
  (forall z, project P z = z <-> range (graph G) z) ->
  slope D <= 1/2 -> slope G <= 1/2 ->
  (slope (D-G))^+2 <= 2*(ON (project S-project P))^+2.
Proof.
move=> frame S_graph P_graph small_D small_G.
have menne := mk2_8_2_projections_menne frame.
have [is_j [is_i [_ [_ [jp [_ [pi0 [_ project_T]]]]]]]] := mk2_9_2_comparison_frame frame.
have norm_lift A : ON (lift A) = slope A.
  have A0 := @hom_operator_norm_nonnegative R (E k) (E l) _ _ (IP k) (IP l) k _ (@coordinate_basisP R k) A.
  have L0 := @hom_operator_norm_nonnegative R (E n) (E n) _ _ (IP n) (IP n) n _ (@coordinate_basisP R n) (lift A).
  apply/eqP; rewrite eq_le; apply/andP; split.
  - apply: (@hom_operator_norm_least R (E n) (E n) _ _ (IP n) (IP n) n _ (@coordinate_basisP R n) _ _ A0)=> z.
    rewrite !hom_compE (orthogonal_map_norm (IP l) (IP n) is_i).
    have size := @hom_operator_norm_bound R (E k) (E l) _ _ (IP k) (IP l) k _ (@coordinate_basisP R k) A (p z).
    exact: le_trans size (ler_wpM2l A0 (menne_projection_contract menne z).1).
  apply: (@hom_operator_norm_least R (E k) (E l) _ _ (IP k) (IP l) k _ (@coordinate_basisP R k) _ _ L0)=> x.
  have size := @hom_operator_norm_bound R (E n) (E n) _ _ (IP n) (IP n) n _ (@coordinate_basisP R n) (lift A) (j x).
  by move: size; rewrite !hom_compE jp (orthogonal_map_norm (IP l) (IP n) is_i)
    (orthogonal_map_norm (IP k) (IP n) is_j).
have domain A z : lift A (project T z) = lift A z by rewrite project_T !hom_compE jp.
have normal A z : project T (lift A z) = 0 by rewrite project_T !hom_compE pi0 (lin0 (hom_linear j)).
have graphE z A : range (graph A) z <-> exists y, project T y = y /\ z = y+lift A y.
  split.
  - move=> [x _ <-]; exists (j x); split; first by rewrite project_T hom_compE jp.
    by rewrite hom_addE !hom_compE jp.
  - move=> [y [fixed_y ->]]; exists (p y); first exact I.
    have basis_y : j (p y) = y by move: fixed_y; rewrite project_T hom_compE.
    by rewrite hom_addE !hom_compE basis_y.
have P_graph' z := iff_trans (P_graph z) (graphE z G).
have S_graph' z := iff_trans (S_graph z) (graphE z D).
have [_ compared] := @allard_8_9_5 R n k T P S (lift G) (lift D)
  (domain G) (domain D) (normal G) (normal D) P_graph' S_graph'.
change (is_true ((1-(ON (project P-project T))^+2)*(ON (lift G-lift D))^+2 <=
  (1+(ON (lift D))^+2)*(ON (project P-project S))^+2)) in compared.
have difference : lift D-lift G = lift (D-G).
  apply: hom_ext=> x.
  rewrite (linB (hom_eval_linear _)) !hom_compE
    (linB (hom_eval_linear _)) (linB (hom_linear i)).
  reflexivity.
have lift_dist : ON (lift G-lift D) = ON (lift D-lift G) :=
  hom_operator_norm_distC (IP n) (IP n) (@coordinate_basisP R n) (lift G) (lift D).
rewrite lift_dist difference !norm_lift in compared.
have gap_bound := @mk2_9_14_tangent_gap_le_slope R k l T P p q G frame P_graph.
have gap0 : 0 <= ON (project P-project T) by exact: hom_operator_norm_nonnegative.
have geom := le_trans gap_bound small_G.
have half0 : 0 <= (1/2:R) by rewrite divr_ge0 ?ler0n.
have gap_square : (ON (project P-project T))^+2 <= (1/2:R)^+2.
  by rewrite (ler_sqr gap0 half0); exact geom.
have D0 : 0 <= slope D by exact: hom_operator_norm_nonnegative.
have D_square : (slope D)^+2 <= (1/2:R)^+2.
  by rewrite (ler_sqr D0 half0); exact small_D.
have project_dist : ON (project P-project S) = ON (project S-project P) :=
  hom_operator_norm_distC (IP n) (IP n) (@coordinate_basisP R n) (project P) (project S).
rewrite project_dist in compared.
have norm_diff := sqr_ge0 (slope (D-G)).
have norm_gap := sqr_ge0 (ON (project S-project P)).
have lower : (3/4:R) <= 1-(ON (project P-project T))^+2 by nra.
have upper : 1+(slope D)^+2 <= (5/4:R) by nra.
have weighted := le_trans (ler_wpM2r norm_diff lower) (le_trans compared (ler_wpM2r norm_gap upper)).
have positive : 0 < (3/4:R) by rewrite divr_gt0 ?ltr0n.
have coefficient : (5/4:R) <= (3/4)*2 by lra.
have scaled := le_trans weighted (ler_wpM2r norm_gap coefficient).
rewrite -(mulrA (3/4:R) 2 ((ON (project S-project P))^+2)) in scaled.
by move: scaled; rewrite ler_pM2l.
Qed.

End ComparisonSheetSlope.

Section ComparisonAffineSlope.
Variables (R : realType) (k l Q : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation op := (@euclidean_operator_norm R k l).
Variables (b : 'I_Q -> E l) (D : 'I_Q -> Hom (E k) (E l)).

Lemma mk2_9_3_affine_operator_slope (a : E k) :
  (menne_affine_metric_slope b D a <= (Num.sqrt (\sum_i (op (D i))^+2))%:E)%E.
Proof.
pose c := Num.sqrt (\sum_i (op (D i))^+2).
have c0 : 0 <= c := sqrtr_ge0 _.
apply: (menne_affine_metric_slope_bound b D a c0).2=> x y.
apply: le_trans (menne_affine_matching_upper b D x y) _.
pose v := x-y.
have size0 : 0 <= N k v := inner_norm_nonnegative (IP k) v.
rewrite /menne_affine_direction_length -/v.
have bound : \sum_i (N l (D i v))^+2 <= (\sum_i (op (D i))^+2)*(N k v)^+2.
  rewrite big_distrl; apply: ler_sum=> i _.
  have D0 : 0 <= op (D i) := hom_operator_norm_nonnegative _ _ _ _.
  have size := @hom_operator_norm_bound R (E k) (E l) _ _ (IP k) (IP l) k _
    (@coordinate_basisP R k) (D i) v.
  have square := lerXn2r 2 (inner_norm_nonnegative (IP l) _) (mulr_ge0 D0 size0) size.
  by move: square; rewrite exprMn.
apply: le_trans (ler_wsqrtr bound) _.
have sum0 : 0 <= \sum_i (op (D i))^+2 by apply: sumr_ge0=> i _; exact: sqr_ge0.
by rewrite (sqrtrM _ sum0) sqrtr_sqr ger0_norm.
Qed.

End ComparisonAffineSlope.
