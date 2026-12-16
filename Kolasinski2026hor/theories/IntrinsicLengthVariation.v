(** MK2, Remark 3.7. Euclidean curve variation gives the extrinsic
    lower bound for the intrinsic distance of a submanifold. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import TensorUP GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanCoordinateMetric EuclideanStiefelInnerSplitting
  InnerNorm InnerMetric RealMetricBackground CurveVariationUP MetricCurveLocalization
  ExtendedRealOrderTopology ExtendedRealBounds LipschitzUP LipschitzIntervalRetraction
  StieltjesSubstitution PositiveSymmetricNormFactor FrozenTensorCurveLength
  RiemannianCurveCost RiemannianConstantTensor RiemannianCurveRetraction.
From MK2 Require Import IntrinsicCurveLength IntrinsicDistance.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section IntrinsicLengthVariation.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation EM := (inner_metric_space hP).
Local Notation RM := (real_line_metric R).
Local Notation g := (@mk2_euclidean_tensor R n).

(** Source for [mk2_euclidean_identity_factor]: the identity is the
    positive factor in Federer 3.2.46 for the Euclidean tensor. *)
Lemma mk2_euclidean_identity_factor :
  is_positive_symmetric_norm_factor hP (linear_id E).
Proof.
constructor.
- by move=> x y.
- by move=> x y.
- by move=> y; exists y.
- by move=> v.
exists (@coordinate_basis R n); split; first exact: coordinate_basisP.
split; first exact: euclidean_coordinate_orthonormal_family.
move=> i; rewrite euclidean_coordinate_unit_norm; split; first exact: ltr01.
by rewrite scale1r.
Qed.

(** Source for [mk2_intrinsic_curve_length_variation]: MK2 3.7,
    the constant-tensor case of Federer's length comparison in
    3.2.46. Only the values on the original parameter interval
    enter the variation and the length. *)
Lemma mk2_intrinsic_curve_length_variation (M : set EM) x y (C : RM -> EM) a b :
  (a < b)%R -> is_riemannian_admissible_curve M x y C a b ->
  mk2_intrinsic_curve_length C a b = curve_variation C a b.
Proof.
move=> hab hC.
have [_ [_ ->]] := mk2_intrinsic_curve_length_integral hC.
have hAd : is_riemannian_admissible_curve setT x y C a b.
  by move: hC=> [hAB [hLip [hImage [hStart hEnd]]]]; repeat split=> //.
rewrite (@riemannian_retracted_curve_cost R n setT g (riemannian_constant_tensor hP)
  x y C a b hAd).
have [L [_ hL]] := hC.2.1.
pose D := fun t : RM => C (segment_retraction a b t).
have hD := @metric_curve_retraction_lipschitz R [the metricType R of EM]
  C a b L (ltW hab) hL.
rewrite (@frozen_tensor_curve_cost_variation R n _ hP (linear_id E)
  D L a b mk2_euclidean_identity_factor hD hab).
apply: metric_curve_variation_equal_on=> t ht.
change (D t = C t).
by rewrite /D (segment_retraction_id ht).
Qed.

(** Source for [mk2_intrinsic_distance_lower]: MK2 3.7 and the
    lower length comparison in Federer 3.2.46. Every competitor
    has length at least its Euclidean endpoint distance. *)
Lemma mk2_intrinsic_distance_lower (M : set EM) (x y : EM) :
  (mdist x y)%:E <= mk2_intrinsic_distance M x y.
Proof.
apply: extended_real_inf_greatest=> z [C [a [b [hab [hC ->]]]]].
rewrite (mk2_intrinsic_curve_length_variation hab hC).
rewrite -hC.2.2.2.1 -hC.2.2.2.2.
exact: curve_variation_ge_distance (ltW hab).
Qed.
End IntrinsicLengthVariation.
