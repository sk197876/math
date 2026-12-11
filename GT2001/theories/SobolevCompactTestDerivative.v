(** Gilbarg and Trudinger (2001), §7.3, (7.16), p. 149, and
    §7.5, (7.22), p. 153. For a smooth compact test its actual
    differentiated test represents the coordinate weak derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  FiniteCoordinates InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormClassOneUP NormClassOneRestriction Distributions DistributionIteratedDerivative
  SymmetricMonomialTuples EuclideanLebesgueDimensions MeasureUP MeasureRestriction TotalScalarLpUP.
From GT2001 Require Import WeakDerivative SobolevFirstOrderTest SobolevTraceGradientApproximation
  SobolevCompactTestLp SobolevLocalIntegrability.
From GT2001 Require Import SobolevClassicalDerivative.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevCompactTestDerivative.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation diff := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU E ev hE D hD).
Local Notation word i := (symmetric_monomial_tuple (@coordinate_basis R m) (gt_one_coordinate_multiindex i)).
Theorem gt_7_22_compact_test_coordinate_weak_derivative_lone (phi : DT) i :
  @has_weak_derivative R m U hU 1%N (gt_one_coordinate_multiindex i) (tv phi) (tv (diff (word i) phi)).
Proof.
have [C [L [_ [_ hSmooth]]]] := @gt_7_22_smooth_test_whole_extension R m U hU phi.
have hLocal psi : @locally_integrable R m U (tv psi).
  exact: (@gt_7_22_lone_locally_integrable R m U (tv psi)
    (@gt_7_24_smooth_test_lp R m U hU psi 1 (lexx _))).
have hField : is_norm_class_one_field NX NS U (tv phi) L.
  exact: (@norm_class_one_field_open_restriction R X R^o NX NS setT U (tv phi) L
    (fun _ _ => Logic.I) hU hSmooth).
apply: (@gt_7_22_classical_first_weak_derivative_on R m U hU (tv phi) L i (tv (diff (word i) phi))
  hField (hLocal phi) (hLocal (diff (word i) phi))).
move=> x hx.
exact: (@gt_7_22_first_test_derivative R m U hU phi i x (L x) hx
  (@norm_class_one_differential R X R^o NX NS U (tv phi) L hField x hx)).
Qed.
Theorem gt_7_22_compact_test_coordinate_weak_derivative (p mass : R)
    (hp : 1 < p) (hMass : 0 <= mass) (hFin : mu setT=mass%:E) (phi : DT) i :
  @has_weak_derivative R m U hU 1%N (gt_one_coordinate_multiindex i) (tv phi) (tv (diff (word i) phi)).
Proof.
exact: gt_7_22_compact_test_coordinate_weak_derivative_lone.
Qed.
End SobolevCompactTestDerivative.
