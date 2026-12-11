(** Federer (1969), 4.1.31, pp. 389, 391–392:
    an oriented submanifold acts by the
    original Hausdorff pairing integral. These
    independent specifications choose neither a
    current nor an integral value. Current
    existence under the original local finiteness
    assumptions is a separate obligation. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom ModuleQuotient RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing CurrentCoefficientNorms
  CurrentSpaces CurrentEvaluation OpenSubspaceMeasure HausdorffMeasure
  MeasureIntegralUP SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section SubmanifoldOrientationCurrentSpecification.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation V := (exterior_power X m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation VT := (real_norm_metric_space hVN).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable B : set X.
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Variable zeta : BT -> VT.
Local Notation DT := (@current_test_space R h2 n U hU m).
Local Notation C := (@current_space R h2 n U hU m).
Local Notation H := (@hausdorff_measure R XT m).
Local Notation tau := (@open_subspace_measure R XT B H).

(** Source for [is_submanifold_oriented_integral]:
    the oriented-integral notation introduced in
    4.1.31, p. 391. Its measure
    is exactly Hausdorff measure over B
    with the relative point type. No
    extension of the orienting field beyond
    its original domain is introduced. *)
Definition is_submanifold_oriented_integral (phi : DT) (r : R) : Prop :=
  is_measure_integral tau
    (real_total_integrand (fun b : BT =>
      pairing (zeta b) (@current_test_value R h2 n U hU m phi (set_val b))))
    r%:E.

(** Source for [is_submanifold_orientation_current]:
    the current (H^m restricted to B)
    wedge zeta in 4.1.31(1), p. 389,
    and its integration notation on p. 391.
    Every original test form must have
    the stated actual integral. The
    specification assumes neither continuity of
    a hypothetical action nor existence. *)
Definition is_submanifold_orientation_current (T : C) : Prop :=
  forall phi : DT, is_submanifold_oriented_integral phi
    (@current_value R h2 n U hU m T phi).
End SubmanifoldOrientationCurrentSpecification.
