(** Federer (1969), 4.1.31(1), p. 389:
    the original orientation current has its
    actual locally integrable density representation
    on U. The public all-test Hausdorff
    law determines the current, so the
    representation is derived for every
    current satisfying that law. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import ModuleQuotient RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentCoefficientNorms CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion OpenCurrentDensityUP OpenCurrentDensityExistence
  EuclideanSubmanifoldUP SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationIntegralLaws SubmanifoldOrientationMeasure
  SubmanifoldOrientationDensityField SubmanifoldOrientationCurrentTransport
  HausdorffMeasure MeasureRestriction OpenSubspaceMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section OrientationCurrentRepresentation.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation VT := (real_norm_metric_space hVN).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable B : set X.
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Local Notation UT := (current_domain R n U).
Local Notation H := (@hausdorff_measure R XT m).
Local Notation tau := (@open_subspace_measure R XT U (measure_restrict H B)).
Variable zeta : BT -> VT.
Hypothesis hBU : B `<=` U.
Hypothesis hB : @is_euclidean_submanifold R n m 1 B.
Hypothesis hFinite : forall K : set XT,
  compact K -> K `<=` U -> (H (B `&` K) < +oo)%E.
Hypothesis hZeta : @is_submanifold_orienting_field R h2 n m B zeta.
Variable T : @current_space R h2 n U hU m.
Hypothesis hAction : @is_submanifold_orientation_current R h2 n m U hU B zeta T.

(** Source for [submanifold_orientation_current_representation]:
    the original integral action in
    4.1.31(1), p. 389, has exactly
    the earlier current representation on U.
    The auxiliary field equals zeta
    at every point of B and
    vanishes off B. No global mass
    or caller representation premise is added. *)
Theorem submanifold_orientation_current_representation :
  exists g : X -> V,
    (forall b : BT, g (set_val b) = zeta b) /\
    (forall x, ~B x -> g x = 0) /\
    (forall x, VN (g x) <= 1) /\
    @is_locally_integrable_open_current_density R h2 n m U tau
      (fun x : UT => g (set_val x)) /\
    @is_current_integration_representation R h2 n m U hU T tau
      (fun x : UT => g (set_val x)).
Proof.
have [g [hOn [hOff [hBound hField]]]] :=
  @submanifold_orientation_density_field R h2 n m U hU B zeta hB hFinite hZeta.
have [hTau hRadon] := @submanifold_orientation_measure_radon R n m U hU B hB hFinite.
have [S hRep] := @open_current_from_density_exists R h2 n m U hU tau hTau hRadon
  (fun x : UT => g (set_val x)) hField.
have hS := @submanifold_orientation_current_transport R h2 n m U hU B
  zeta g S hBU hOn hRep.
have hEqual : T = S :=
  @submanifold_orientation_current_unique R h2 n m U hU B zeta T S hAction hS.
exists g; split; first exact hOn.
split; first exact hOff.
split; first exact hBound.
split; first exact hField.
by rewrite hEqual.
Qed.

(** Source for [submanifold_orientation_integration_representable]:
    representability of the actual orientation
    current in 4.1.31(1), p. 389.
    It is a proved consequence of
    the original action and local finiteness. *)
Theorem submanifold_orientation_integration_representable :
  @is_integration_representable_current R h2 n m U hU T.
Proof.
have [g [_ [_ [_ [_ hRep]]]]] := submanifold_orientation_current_representation.
exists tau,(fun x : UT => g (set_val x)); exact hRep.
Qed.
End OrientationCurrentRepresentation.
