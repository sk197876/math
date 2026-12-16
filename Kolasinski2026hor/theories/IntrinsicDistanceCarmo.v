(** MK2, Remark 3.7. The piecewise class-one expression of
    do Carmo's Chapter 7, Definition 2.4 agrees with the original
    Lipschitz-curve infimum in the induced Euclidean metric. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric RealMetricBackground ExtendedRealOrderTopology ExtendedRealBounds
  EuclideanSubmanifoldUP RiemannianCurveCost.
From Carmo1992 Require Import PiecewiseCurveDistance.
From MK2 Require Import IntrinsicCurveLength IntrinsicDistance.
From MK2 Require Import IntrinsicDistanceClassOne.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [mk2_intrinsic_distance_carmo]: the concluding assertion
    of MK2 3.7, with the piecewise-curve convention of do Carmo,
    Chapter 7, Definition 2.4 applied in class one. Every piecewise
    class-one competitor is Lipschitz on the full compact interval.
    A class-one competitor supplies the single-piece case. *)
Theorem mk2_intrinsic_distance_carmo (R : realType) n m
    (M : set (inner_metric_space (@euclidean_inner_productP R n)))
    (hM : @is_euclidean_submanifold R n m 1 M) x y :
  mk2_intrinsic_distance M x y =
  @carmo_piecewise_distance R n (@carmo_class_one_piece R n) M x y.
Proof.
apply/eqP; rewrite eq_le; apply/andP; split.
- apply: extended_real_inf_greatest=> z [C [a [b [hPiece [hRange [hStart [hEnd ->]]]]]]].
  have hab := carmo_piecewise_curve_nonempty_interval hPiece.
  have hC : is_riemannian_admissible_curve M x y C a b.
    split; first exact (ltW hab).
    split; first exact: carmo_piecewise_class_one_lipschitz hPiece.
    by repeat split.
  have [_ [_ hCost]] := mk2_intrinsic_curve_length_integral hC.
  change (mk2_intrinsic_distance M x y <=
    riemannian_curve_cost (@mk2_euclidean_tensor R n) C a b).
  rewrite -hCost; apply: extended_real_inf_lower.
  by exists C,a,b; repeat split=> //.
- rewrite -(@mk2_intrinsic_distance_class_oneE R n M m hM x y).
  apply: extended_real_inf_greatest=> z [C [a [b [hab [hC [hClass ->]]]]]].
  have [_ [_ hCost]] := mk2_intrinsic_curve_length_integral hC.
  rewrite hCost; apply: extended_real_inf_lower.
  exists C,a,b; split.
  + exact (@carmo_curve_one_piece R (@carmo_class_one_piece R n C) a b hab hClass).
  + exact (conj hC.2.2.1 (conj hC.2.2.2.1 (conj hC.2.2.2.2 erefl))).
Qed.
