(** MK2, Definition 3.6 and Remark 3.7. On a connected class-one
    submanifold, the actual intrinsic distance is finite. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric ExtendedRealOrderTopology EuclideanSubmanifoldUP
  RelativeOpenLocalNeighbourhood.
From MK2 Require Import IntrinsicDistance.
From MK2 Require Import IntrinsicDistanceLaws IntrinsicDistanceLocalComparison.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [mk2_intrinsic_distance_finite]: MK2 3.6–3.7.
    The points at finite distance from a fixed point form a
    relatively open and relatively closed subset, by the local
    comparison of Federer 3.2.46 and the triangle inequality. *)
Theorem mk2_intrinsic_distance_finite (R : realType) n m
    (M : set (inner_metric_space (@euclidean_inner_productP R n))) :
  @is_euclidean_submanifold R n m 1 M -> connected M ->
  forall x y, M x -> M y -> mk2_intrinsic_distance M x y < +oo.
Proof.
move=> hM hConnected x y hx hy.
pose rho := mk2_intrinsic_distance M.
pose C := [set z | M z /\ rho x z < +oo].
pose D := [set z | M z /\ ~ (rho x z < +oo)].
have hLocal z : M z -> nbhs z [set w | M w ->
    (rho x w < +oo <-> rho x z < +oo)].
  move=> hz.
  have [L [r [_ [hr hUpper]]]] := mk2_intrinsic_distance_local_upper hM hz.
  apply: (metricType_numDomainType.nbhs_mdistP z _).2.
  exists r=> // w hw hMw.
  have hNear : (inner_norm (@euclidean_inner_productP R n) (w-z) < r)%R.
    change (is_true (inner_norm (@euclidean_inner_productP R n) (z-w) < r)%R) in hw.
    by rewrite -[(w-z)%R]opprB inner_normN.
  have hzw := le_lt_trans (hUpper w hMw hNear) (ltry _).
  have hwz : rho w z < +oo by rewrite /rho mk2_intrinsic_distance_symmetric.
  split=> hFin.
  - exact: le_lt_trans (mk2_intrinsic_distance_triangle M x w z) (lte_add_pinfty hFin hwz).
  - exact: le_lt_trans (mk2_intrinsic_distance_triangle M x z w) (lte_add_pinfty hFin hzw).
have hCopen : relatively_open_set M C.
  apply: relative_open_local_neighbourhood; first by move=> z [hz _].
  move=> z [hz hFin].
  apply: (filterS _ (hLocal z hz))=> w hw hMw.
  by split=> //; exact ((hw hMw).2 hFin).
have [V [hV hDV]] : relatively_open_set M D.
  apply: relative_open_local_neighbourhood; first by move=> z [hz _].
  move=> z [hz hNotFin].
  apply: (filterS _ (hLocal z hz))=> w hw hMw.
  split=> // hFin; exact: hNotFin ((hw hMw).1 hFin).
have hCclosed : exists2 W, closed W & C = M `&` W.
  exists (~` V); first exact: open_closedC hV.
  apply/seteqP; split=> z.
  - move=> [hz hFin]; split=> // hzV.
    have hzD : D z by rewrite hDV.
    exact: hzD.2 hFin.
  - move=> [hz hzV]; split=> //.
    apply: contrapT => hNotFin; apply: hzV.
    have hzD : D z by split.
    by rewrite hDV in hzD; exact hzD.2.
have hNonempty : C !=set0.
  exists x; split=> //.
  by rewrite /rho (mk2_intrinsic_distance_self hx); exact: ltry.
have hCO : exists2 O, open O & C = M `&` O.
  have [O [hO hEq]] := hCopen; by exists O.
have hWhole : C = M := hConnected C hNonempty hCO hCclosed.
have hyC : C y by rewrite hWhole.
exact hyC.2.
Qed.
