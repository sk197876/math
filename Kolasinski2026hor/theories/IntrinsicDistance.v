(** MK2, Definition 3.6. The infimum of the intrinsic lengths
    of Lipschitz curves on nondegenerate compact intervals. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric RealMetricBackground ExtendedRealOrderTopology ExtendedRealBounds
  RiemannianCurveCost RiemannianConstantTensor RiemannianCurveConstant
  RiemannianDistanceUP RiemannianDistance.
From MK2 Require Import IntrinsicCurveLength.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section IntrinsicDistance.
Variables (R : realType) (n : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation EM := (inner_metric_space hP).
Local Notation RM := (real_line_metric R).
Local Notation g := (@mk2_euclidean_tensor R n).

(** Source for [mk2_intrinsic_distance]: MK2 3.6, the printed
    infimum of the integrals over -infinity < a < b < infinity.
    Membership of the whole interval image, both endpoint equalities,
    and interval Lipschitz continuity are in the admissibility clause. *)
Definition mk2_intrinsic_distance (M : set EM) (x y : EM) : \bar R :=
  extended_real_inf [set z | exists (C : RM -> EM) (a b : R),
    (a < b)%R /\ is_riemannian_admissible_curve M x y C a b /\
    z = mk2_intrinsic_curve_length C a b].

(** Source for [mk2_intrinsic_distance_federer]: MK2 3.6 and 3.7,
    identification with the constant-Euclidean-tensor curve infimum
    of Federer 3.2.46. A collapsed Federer interval can only join
    a point to itself. For that pair, the constant curve on [0,1]
    supplies the same zero cost in the manuscript's class. *)
Theorem mk2_intrinsic_distance_federer (M : set EM) (x y : EM) :
  mk2_intrinsic_distance M x y = riemannian_distance M g x y.
Proof.
have hR := riemannian_distance_laws M g x y.
apply/eqP; rewrite eq_le; apply/andP; split.
- apply: (riemannian_distance_greatest hR)=> C a b hC.
  have [_ [_ hCost]] := mk2_intrinsic_curve_length_integral hC.
  case: (ltP a b)=> hab.
    rewrite -hCost; apply: extended_real_inf_lower.
    by exists C,a,b; repeat split=> //.
  have [hba [_ [hImage [hStart hEnd]]]] := hC.
  have habE : a = b by apply/eqP; rewrite eq_le hba hab.
  subst b.
  have hx : M x by rewrite -hStart; apply: hImage; rewrite lexx.
  have hxy : x = y by rewrite -hStart -hEnd.
  have hConst := @riemannian_constant_curve_admissible R n M x hx.
  have [_ [_ hConstCost]] := mk2_intrinsic_curve_length_integral hConst.
  have hZero : mk2_intrinsic_curve_length (fun _ : RM => x) 0%R 1%R = 0.
    rewrite hConstCost; exact: (@riemannian_constant_curve_cost R n setT g
      (riemannian_constant_tensor hP) x I 0%R 1%R).
  apply: le_trans (riemannian_curve_cost_nonnegative g C a a).
  apply: extended_real_inf_lower.
  exists (fun _ : RM => x),0%R,1%R; split; first exact: ltr01.
  by rewrite -hxy; split=> //; rewrite hZero.
- apply: extended_real_inf_greatest=> z [C [a [b [_ [hC ->]]]]].
  have [_ [_ ->]] := mk2_intrinsic_curve_length_integral hC.
  exact (@riemannian_distance_curve_bound R n M g x y _ hR C a b hC).
Qed.
End IntrinsicDistance.
