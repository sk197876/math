(** Federer (1969), 4.1.31(1), p. 389:
    the original orienting field and local
    Hausdorff finiteness define an actual current.
    Its independent Hausdorff action precedes
    this existence proof. Current continuity
    follows from the earlier original-U
    density theorem, rather than a new axiom. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import ModuleQuotient RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentCoefficientNorms CurrentDomain CurrentSpaces
  EuclideanSubmanifoldUP SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationMeasure SubmanifoldOrientationDensityField
  SubmanifoldOrientationCurrentTransport OpenCurrentDensityExistence
  HausdorffMeasure MeasureRestriction OpenSubspaceMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_orientation_current_exists]:
    the current in 4.1.31(1), p. 389,
    exists under exactly the original
    local Hausdorff finiteness, class-one and
    orienting-field conditions. No global
    mass, closedness, properness or additional
    representation premise is imposed. Local
    rectifiability and boundary support are
    separate assertions of the same item. *)
Theorem submanifold_orientation_current_exists (R : realType)
    (h2 : (1+1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (B : set (R_n R n))
    (zeta : set_type (B : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)) :
  let XT := real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n)) in
  let H := @hausdorff_measure R XT m in
  B `<=` U -> @is_euclidean_submanifold R n m 1 B ->
  (forall K : set XT, compact K -> K `<=` U -> (H (B `&` K) < +oo)%E) ->
  @is_submanifold_orienting_field R h2 n m B zeta ->
  exists T : @current_space R h2 n U hU m,
    @is_submanifold_orientation_current R h2 n m U hU B zeta T.
Proof.
move=> XT H hBU hB hFinite hZeta.
have [g [hOn [hOff [hBound hField]]]] :=
  @submanifold_orientation_density_field R h2 n m U hU B zeta hB hFinite hZeta.
have [hTau hRadon] := @submanifold_orientation_measure_radon R n m U hU B hB hFinite.
pose tau := @open_subspace_measure R XT U (measure_restrict H B).
have [T hRep] := @open_current_from_density_exists R h2 n m U hU tau hTau hRadon
  (fun x : current_domain R n U => g (set_val x)) hField.
exists T; exact: (@submanifold_orientation_current_transport R h2 n m U hU B
  zeta g T hBU hOn hRep).
Qed.
