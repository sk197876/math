(** MK2, Remark 3.7. Restricting the length infimum to class-one
    curves gives the same intrinsic distance. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealMetricBackground
  ExtendedRealOrderTopology ExtendedRealBounds ExtendedRealOrderLimit ExtendedRealLimitBounds
  LipschitzUP LipschitzBasic LipschitzIntervalRetraction StieltjesSubstitution
  NormMetric RealNormUP NormClassOneUP NormedCurveDerivativeUP
  EuclideanSubmanifoldUP RiemannianCurveCost RiemannianCurveRetraction
  RiemannianConstantTensor.
From MK2 Require Import IntrinsicCurveLength IntrinsicDistance.
From MK2 Require Import IntrinsicDistanceLaws IntrinsicCurveRetractionApproximation
  IntrinsicCurveLengthConvergence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section IntrinsicDistanceClassOne.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation EM := (inner_metric_space hP).
Local Notation RM := (real_line_metric R).
Local Notation abs := (fun t : R^o => (`|t|)%R).
Local Notation g := (@mk2_euclidean_tensor R n).

(** Source for [mk2_curve_class_one_on_interval]: the class-one
    competitors of MK2 3.7, represented by an ambient class-one
    parameter map on a neighbourhood of the closed interval. *)
Definition mk2_curve_class_one_on_interval (C : RM -> EM) a b :=
  exists U : set R^o, (forall t, (a <= t <= b)%R -> U t) /\ norm_class_one abs N U C.

(** Source for [mk2_intrinsic_distance_class_one]: the class-one
    length infimum of MK2 3.7, taken over the same finite intervals
    and with the same endpoint, image and length conditions as 3.6. *)
Definition mk2_intrinsic_distance_class_one (M : set EM) (x y : EM) : \bar R :=
  extended_real_inf [set z | exists (C : RM -> EM) (a b : R),
    (a < b)%R /\ is_riemannian_admissible_curve M x y C a b /\
    mk2_curve_class_one_on_interval C a b /\ z = mk2_intrinsic_curve_length C a b].

(** Source for [mk2_intrinsic_distance_class_oneE]: MK2 3.7.
    Starting with any Lipschitz competitor, regularise its ambient
    extension, correct the endpoints and retract onto M. The
    approximating lengths converge to the original length. *)
Theorem mk2_intrinsic_distance_class_oneE (M : set EM) m
    (hM : @is_euclidean_submanifold R n m 1 M) (x y : EM) :
  mk2_intrinsic_distance_class_one M x y = mk2_intrinsic_distance M x y.
Proof.
apply/eqP; rewrite eq_le; apply/andP; split.
- apply: extended_real_inf_greatest=> z [C [a [b [hab [hC ->]]]]].
  pose D := fun t : RM => C (segment_retraction a b t).
  have hD : is_riemannian_admissible_curve M x y D a b := riemannian_retracted_curve_admissible hC.
  have hDC t : M (D t) := metric_curve_retraction_image hC.1 hC.2.2.1 t.
  have [L [_ hL]] := hC.2.1.
  have hDLip := @metric_curve_retraction_lipschitz R [the metricType R of EM]
    C a b L hC.1 hL.
  have hNormLip t u : (N (D t-D u) <= L* `|t-u|)%R := hDLip.2 t u I I.
  have [Q [W [U [K [hK [hClass [hTrace [hBound hConv]]]]]]]] :=
    @mk2_retracted_curve_approximations R n m M hM D a b L hab hDLip.1 hNormLip hDC.
  have hQLip j : @is_metric_lipschitz_bound R [the metricType R of RM]
      [the metricType R of EM] `[a,b] (Q j) K.
    split=> // t u ht hu; apply (hBound j t u);
      by move: ht hu; rewrite /mkset !in_itv.
  have hQ j : is_riemannian_admissible_curve M x y (Q j) a b.
    split; first exact (ltW hab).
    split; first exact: metric_lipschitz_of_bound (hQLip j).
    split.
    - move=> t ht; exact (hTrace j t ht).2.1.
    - split.
      + exact (etrans (hClass j).2.1 hD.2.2.2.1).
      + exact (etrans (hClass j).2.2 hD.2.2.2.2).
  have hDeriv j t (ht : (a < t < b)%R) :
      has_normed_curve_derivative N (Q j) t (W j t).
    have /andP [hat htb] := ht.
    have ht' : (a <= t <= b)%R by rewrite (ltW hat) (ltW htb).
    exact (hTrace j t ht').2.2.
  have hLength := mk2_intrinsic_curve_lengths_converge hab hD hDLip hQ hQLip hDeriv hConv.
  have [_ [_ hCostC]] := mk2_intrinsic_curve_length_integral hC.
  have [_ [_ hCostD]] := mk2_intrinsic_curve_length_integral hD.
  rewrite hCostC (@riemannian_retracted_curve_cost R n setT g (riemannian_constant_tensor hP)
    x y C a b (mk2_intrinsic_curve_ambient_admissible hC)) -hCostD.
  apply: extended_order_limit_lower_bound hLength _=> j.
  apply: extended_real_inf_lower.
  exists (Q j),a,b; split=> //; split; first exact: hQ j.
  split=> //; exists (U j); split; last exact (hClass j).1.
  by move=> t ht; exact (hTrace j t ht).1.
- apply: extended_real_inf_greatest=> z [C [a [b [hab [hC [_ ->]]]]]].
  apply: extended_real_inf_lower; by exists C,a,b; split=> //.
Qed.
End IntrinsicDistanceClassOne.
