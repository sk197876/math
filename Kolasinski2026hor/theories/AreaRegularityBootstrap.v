(** MK2, Lemma 7.6. Apply Federer 5.2.15(7) to the
    modified-area equation and obtain every finite differentiability class. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerNorm InnerMetric InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric InnerNormTopologyAdapters NormDifferentialUP NormRegularity
  NormRegularityOperations CurrentMapDifferential SymmetricForms EllipticSystemForms
  HolderConstant RegularityStatement Federer5215Final HoLegendre
  MeasureSubsetIntegral SummableRealFunctionUP.
From MK2 Require Import HomogeneousIntegrand HomogeneousEstimate LegendreSet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RegularityBootstrap.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NH := (inner_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation D := (@current_map_differential R m k).
Local Notation Leb := (@euclidean_lebesgue_measure R m).

Theorem mk2_7_6_smooth_from_holder_solution (G : H -> R^o) (dG : H -> Hom H R^o)
    (Hess : H -> S_m H R^o 2) (lam : R) (U : set X) (f : X -> Y) :
  (0 < m)%N -> 0 < lam ->
  norm_class_all_orders GH GS setT G ->
  (forall z, has_norm_differential NH NS setT G z (dG z)) ->
  (forall s u, exists L : Hom H R^o,
    has_norm_differential NH NS setT (fun t => dG t u) s L /\
    forall v, L v = Hess s [tuple u; v]) ->
  (forall s t, lam * NH t ^+ 2 <= elliptic_form_value (Hess s) t t <=
    lam^-1 * NH t ^+ 2) ->
  @open T U -> norm_class GX GY U f 1%N ->
  (@holder_constant R T TH U (D U f : T -> TH) (1/2) < +oo)%E ->
  (forall theta, is_elliptic_system_test U theta ->
    is_measure_subset_integral Leb U
      (real_total_integrand (fun x => dG (D U f x) (D U theta x))) 0%:E) ->
  norm_class_all_orders GX GY U f.
Proof.
move=> hm hlam hG hdG hHess hBounds hOpen hf hHolder hEq j.
pose q := maxn 2 j.
have hq : (2 <= q)%N := leq_maxl 2 j.
pose F := @mk2_6_31_lifted_integrand R m k G.
pose A x := Hess (D U f x).
have hc : 0 < lam/2 by rewrite divr_gt0 ?ltr0n.
have hSecond x u v :
    regularity_second setT F ((0,0),u) ((0,0),v) (regularity_lift U f x) =
      A x [tuple u;v].
  have [L [hL hValue]] := hHess (D U f x) u.
  exact (etrans (@mk2_6_31_lifted_second R m k G dG (regularity_lift U f x)
    ((0,0),u) ((0,0),v) L (hG 2%N) hdG hL) (hValue v)).
have hHyp : federer_5_2_15_hypotheses q setT F U f (1/2) A.
  split; first exact hq.
  split; first exact: openT.
  split; first exact: (mk2_6_31_lifted_class (hG q.+1)).
  split; first exact: (inner_norm_openP hX U).1 hOpen.
  split; first exact hf.
  split; first by rewrite divr_gt0 ?ltr0n.
  split; first by rewrite ltr_pdivrMr ?ltr0n ?mul1r ?ltr1n.
  split; first exact hHolder.
  split; first by move=> x hx.
  split; first exact: (mk2_6_31_lifted_equation (hG 1%N) hdG hEq).
  split; first by move=> x hx u v; rewrite hSecond.
  move=> x hx; exists (lam/2).
  have hW := mk2_6_31_hessian_bounds hlam (hBounds (D U f x)).
  exact: (ho_legendre_set_bound hc ((mk2_6_19_ho_legendre_set _ _ _).1 hW)).1.
have [hReg _] := @federer_5_2_15 R m k hm q setT F U f (1/2) A hHyp.
exact: (norm_class_lower (leq_maxr 2 j) hReg.1).
Qed.
End RegularityBootstrap.
