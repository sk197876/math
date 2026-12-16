(** Kolasiński, Lemma 9.14. Apply Corollary 5.5 to the cutoff
    graph to compare the tilt at the nearest point with the tilt
    above the same base point. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric FiniteCoordinates HilbertFormCompactness EuclideanHomOperator
  InnerProductUP InnerProductLaws OrthogonalMaps AdjointUP InnerNearestUP NormDifferentialUP
  TangentConeUP EuclideanSubmanifoldUP GrassmannSubspaces.
From Federer1959 Require Import ReachDefinition NearestPointContinuity NearestPointDisplacements
  NearestDistanceGradient.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardFiniteTangentProjector
  AllardSubmanifoldCharts AllardZeroSetTangencyOpen.
From MK2 Require Import GraphTiltComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonTiltDistance.
Variables (R : realType) (n k : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation B d := (@euclidean_inner_product R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation E d := (R_n R d).
Local Notation P := (Hom (E n) (E n)).
Local Notation J := (Hom (E k) (E n)).
Local Notation onorm := (@euclidean_operator_norm R n n).
Local Notation tangent := (@allard_finite_tangent_projector R n k).
Local Notation proj := (is_orthogonal_projector (IP n) (@coordinate_basisP R n) k).
Variables (w : E k -> E n) (p : Hom (E n) (E k)) (j : J) (Dw : E k -> J).
Local Notation M := (w @` setT).
Local Notation nearest := (@federer1959_nearest_point R n M).
Local Notation distance := (@federer1959_distance R n M).

Theorem mk2_9_14_tilt_gap_to_distance (s : R) (z : E n) (S : projection_grassmann R n k) :
  0 < s -> @is_euclidean_submanifold R n k 2 M ->
  is_orthogonal_map (B k) (B n) (hom_as_linear j) ->
  is_adjoint (B k) (B n) (hom_as_linear j) (hom_as_linear p) -> cancel w p ->
  (forall x y, N n ((w x-j x)-(w y-j y)) <= (1/16)*N k (x-y)) ->
  (forall x, has_norm_differential (N k) (N n) setT w x (Dw x)) ->
  (forall x y, @euclidean_operator_norm R k n (Dw x-Dw y) <= (16*s)^-1*N k (x-y)) ->
  federer1959_unp M z ->
  `|onorm ((set_val S:P)-tangent M (nearest z))-onorm ((set_val S:P)-tangent M (w (p z)))|
    <= s^-1*fine (distance z).
Proof.
move=> s0 manifold is_j adjoint retract slope diff curvature unp_z.
have K0 : 0 <= (16*s)^-1 by rewrite invr_ge0 mulr_ge0 ?ler0n ?ltW.
have gamma0 : 0 < (1/16:R) by rewrite divr_gt0 ?ltr0n.
have [H [G [is_H [is_G [fix_H [fix_G [gap tilt_gap deriv_gap final_gap]]]]]]] :=
  @mk2_5_5_graph_tilt R n k w p j setT Dw (1/16) (16*s)^-1 z (set_val S)
    is_j adjoint retract gamma0 slope (projection_grassmannP S) K0
    (fun x _ => diff x) (fun x y _ _ => curvature x y) unp_z (fun _ _ => Logic.I).
have Mk : M (nearest z) := inner_nearest_member_law (federer1959_nearest_point_specification unp_z).1.
have Mb : M (w (p z)) by exists (p z).
have identify x (T : P) : M x -> proj T -> (forall v, T v = v <-> norm_tangent_cone (N n) M x v) ->
    T = tangent M x.
  move=> Mx is_T same.
  have real_T := @allard_finite_tangent_projector_specification R n k M 2%N x isT manifold Mx.
  have [_ [W [W_eq W_proj]]] := real_T.
  apply: (@allard_finite_tangent_projector_unique R n k M x T _ _ real_T).
  split; first exact Mx.
  exists W; split; first exact W_eq.
  split.
  - move=> v; rewrite -W_eq.
    exact: (same (T v)).1 (orthogonal_projector_idempotent is_T v).
  - move=> u v hv.
    have fixed : T v = v by apply/same; rewrite W_eq.
    by rewrite (bilBl (inner_bilinear (IP n))) (orthogonal_projector_symmetric is_T u v) fixed subrr.
rewrite -(identify _ _ Mk is_H fix_H) -(identify _ _ Mb is_G fix_G).
apply: le_trans gap (le_trans tilt_gap (le_trans deriv_gap (le_trans final_gap _))).
have distance0 : 0 <= fine (distance z) := federer1959_distance_fine_nonnegative M z.
have root : Num.sqrt (1+(1/16:R)^+2) <= 2.
  rewrite -(ler_sqr (sqrtr_ge0 _) (ler0n R 2)) sqr_sqrtr; nra.
have factor : (16*s)^-1*(1/16)*(2:R) <= s^-1.
  have exact_factor : (16*s)^-1*(1/16)*(2:R) = (1/128)*s^-1.
    have numeric : (16:R)^-1*(1/16)*2 = 1/128 by field.
    rewrite invfM -numeric; ring.
  rewrite exact_factor -{2}[s^-1]mul1r.
  apply: ler_wpM2r; first by rewrite invr_ge0 ltW.
  by rewrite ler_pdivrMr ?ltr0n // mul1r ler1n.
have factor_final := le_trans (ler_wpM2l (mulr_ge0 K0 (ltW gamma0)) root) factor.
exact: (@ler_wpM2r R (fine (distance z)) distance0 _ _ factor_final).
Qed.

End ComparisonTiltDistance.
