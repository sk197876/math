(** Federer (1969), 4.1.31, pp. 391–392:
    oriented integration is determined by
    the actual Hausdorff pairing integral.
    Under the printed boundary-current equality,
    the earlier boundary evaluation law
    is precisely the final Stokes formula. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ModuleQuotient RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentCoefficientNorms CurrentSpaces CurrentEvaluation
  CurrentBoundary CurrentTestExteriorDerivative MeasureIntegralUP
  MeasureIntegralUniqueness SubmanifoldOrientationCurrentUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section OrientedIntegrationLaws.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation C1 := (@current_space R h2 n U hU m.+1).
Local Notation DT := (@current_test_space R h2 n U hU m).
Local Notation d := (@current_test_exterior_derivative R h2 n m U hU).

(** Source for [submanifold_oriented_integral_unique]:
    the real value of the oriented
    integral in 4.1.31, p. 391,
    is unique by the already proved
    integral laws of 2.4.2, p. 81. *)
Theorem submanifold_oriented_integral_unique (B : set X)
    (zeta : set_type (B : set XT) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (phi : DT) (a b : R) :
  @is_submanifold_oriented_integral R h2 n m U hU B zeta phi a ->
  @is_submanifold_oriented_integral R h2 n m U hU B zeta phi b -> a = b.
Proof. move=> hA hB; exact: EFin_inj (measure_integral_unique hA hB). Qed.

(** Source for [submanifold_orientation_current_unique]:
    the pairing integral determines the
    original current in 4.1.31(1), p. 389.
    The original action is retained for
    every test form on arbitrary U. *)
Theorem submanifold_orientation_current_unique (B : set X)
    (zeta : set_type (B : set XT) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (T S : C) :
  @is_submanifold_orientation_current R h2 n m U hU B zeta T ->
  @is_submanifold_orientation_current R h2 n m U hU B zeta S -> T = S.
Proof.
move=> hT hS; apply: current_values_extensional => phi.
exact: submanifold_oriented_integral_unique (hT phi) (hS phi).
Qed.

(** Source for [submanifold_orientation_stokes]:
    the final mathematical assertion of
    4.1.31, p. 392. Given exactly
    the printed equality of the two
    orientation currents under boundary, the
    integral of d phi over A
    equals the integral of phi over B.
    Both statements share their actual
    real integral value on every original
    compactly supported smooth test form. *)
Theorem submanifold_orientation_stokes (A B : set X)
    (eta : set_type (A : set XT) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m.+1))
    (zeta : set_type (B : set XT) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (T : C1) (S : C) :
  @is_submanifold_orientation_current R h2 n m.+1 U hU A eta T ->
  @is_submanifold_orientation_current R h2 n m U hU B zeta S ->
  @current_boundary R h2 n m U hU T = S ->
  forall phi : DT,
    @is_submanifold_oriented_integral R h2 n m.+1 U hU A eta (d phi)
      (@current_value R h2 n U hU m S phi) /\
    @is_submanifold_oriented_integral R h2 n m U hU B zeta phi
      (@current_value R h2 n U hU m S phi).
Proof.
move=> hT hS hBoundary phi; split; last exact: hS phi.
have hIntegral := hT (d phi).
have hValue : @current_value R h2 n U hU m.+1 T (d phi) =
    @current_value R h2 n U hU m S phi.
  by rewrite -current_boundary_evaluation hBoundary.
by rewrite hValue in hIntegral.
Qed.
End OrientedIntegrationLaws.
