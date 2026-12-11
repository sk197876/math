(** Federer (1969), 5.2.2, p. 533. Scalar gradients
    take values in the finite-dimensional inner-product
    space of linear forms on the source. *)
From mathcomp Require Import all_boot all_order all_algebra reals classical_sets
  topology.
From Federer Require Import Hom HomInner HomOperatorNorm HomSpaceNormTopology
  HomUnitLineEvaluation InnerProductUP InnerNorm InnerMetric
  ScalarInnerProduct GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  MetricClosedBalls FiniteNormCompactness HilbertFormCompactness RealNormUP OperatorNorm
  NormDifferentialUP NormDifferentialSealed PartialFunctionExtensionSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ScalarGradient.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation H := (Hom X R^o).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hS := (scalar_inner_productP R).
Local Notation e := (@coordinate_basis R m).
Local Notation he := (@coordinate_basisP R m).
Local Notation NX := (inner_norm hX).
Local Notation NY := (fun t : R^o => `|t|).

(** Source for [elliptic_scalar_gradient_product]: the degree-one
    Hilbert space for the derivatives in Federer 5.2.2, p. 533,
    using the inner product of 1.7.9, p. 35. *)
Definition elliptic_scalar_gradient_product := hom_inner hX hS he.

(** Source for [elliptic_scalar_gradient_productP]: the original
    scalar-gradient Hilbert product in Federer 5.2.2, p. 533,
    satisfies the inner-product laws of 1.7.1. *)
Definition elliptic_scalar_gradient_productP :
  is_inner_product elliptic_scalar_gradient_product :=
  hom_inner_productP hX hS he.
Local Notation hH := elliptic_scalar_gradient_productP.

(** Source for [elliptic_scalar_gradient]: the actual first
    differential in Federer 5.2.2, p. 533. Use an arbitrary
    total representative of the sealed partial differential. *)
Definition elliptic_scalar_gradient (U : set X) (f : X -> R^o) : X -> H :=
  @PartialFunctionExtension.value X H
    (@NormDifferential.value R X R^o NX NY
      (inner_norm_real_norm hX) (@scalar_absolute_value_norm R) U f) 0.

(** Source for [elliptic_scalar_gradient_correct]:
    the differential representative in Federer 5.2.2,
    p. 533 agrees with the actual differential on its domain. *)
Lemma elliptic_scalar_gradient_correct (U : set X) (f : X -> R^o) x (L : H) :
  has_norm_differential NX NY U f x L -> elliptic_scalar_gradient U f x = L.
Proof.
move=> hL.
apply: PartialFunctionExtension.laws.
exact: ((@NormDifferential.laws R X R^o NX NY
  (inner_norm_real_norm hX) (@scalar_absolute_value_norm R) U f x L).2 hL).
Qed.

(** Source for [elliptic_scalar_gradient_apply_bound]: supporting
    the derivative bound in Federer 5.2.2, p. 533.
    Evaluation is bounded by the Hilbert norm via 1.7.9, p. 35. *)
Lemma elliptic_scalar_gradient_apply_bound (L : H) (v : X) :
  `|L v| <= inner_norm hH L * NX v.
Proof.
have hPoint := linear_operator_norm_bound hX hS he (hom_as_linear L) v.
rewrite hom_as_linearE scalar_inner_normE in hPoint.
apply: le_trans hPoint _.
exact: (ler_wpM2r (inner_norm_nonnegative hX v)
  (hom_operator_norm_comparison hX hS he L).1).
Qed.

(** Source for [elliptic_scalar_gradient_norm_ball_compact]:
    supporting pointwise compactness in Federer 5.2.2, p. 533.
    A closed norm ball in the scalar gradient space is compact. *)
Lemma elliptic_scalar_gradient_norm_ball_compact r :
  compact [set L : inner_metric_space hH | inner_norm hH L <= r].
Proof.
have hOne : inner_norm hS (1 : R^o) = 1 by rewrite scalar_inner_normE normr1.
have hSpan (a : R^o) : exists c : R, a = c *: (1 : R^o).
  exists a; change (a = a*1); by rewrite mulr1.
have hScalarBasis := @unit_spanning_singleton_basis R R^o
  (fun a b : R => a*b) hS 1 hOne hSpan.
have [n [b hb]] := hom_space_finite_basis he hScalarBasis.
exact: (@finite_norm_ball_compact R H _ hH (inner_norm hH)
  (inner_norm_real_norm hH) n b hb r).
Qed.
End ScalarGradient.
