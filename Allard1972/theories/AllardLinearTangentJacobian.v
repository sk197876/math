(** Allard (1972), 2.8(6) and 3.5(3), pp. 429 and 432–433.
    For a linear map, the approximate Jacobian on a
    rectifiable carrier is the exterior norm of the
    map composed with the projector onto its tangent plane. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom EuclideanLinearJacobian Adjoint InnerProductLaws FiniteCoordinates
  HilbertFormCompactness NormDifferentialUP NormDifferentialLinear NormOpenDomainLaws PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourceRestriction PartialExteriorIsometricChart MeasureApproximateTangentUP
  MeasureApproximateJacobian HausdorffMeasure MeasureRestriction.
From Allard Require Import AllardGrassmann AllardRectifiableVarifolds AllardProjectionFormula
  AllardJacobians AllardRectifiableMapDifferentials.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

Section LinearTangentJacobian.
Variables (R : realType) (k n m : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E := (R_n R n).
Local Notation F := (R_n R m).
Local Notation X := (inner_metric_space (IP n)).
Local Notation Y := (inner_metric_space (IP m)).
Local Notation HX := (@hausdorff_measure R X k).
Variable L : Hom E F.
Variable A : set X.
Local Notation f := (partial_function_source_restrict A (partial_function_total (L : X -> Y))).
Local Notation phi := (measure_restrict HX A).

Theorem allard_linear_tangent_jacobian (x : X) (S : projection_grassmann R n k) :
  norm_bounded_linear (inner_norm (IP n)) (inner_norm (IP m)) L ->
  A x -> partial_function_graph (@approximate_tangent_plane R n k phi) x S ->
  partial_function_graph (measure_approximate_jacobian phi k k f) x
    (euclidean_linear_jacobian k (hom_comp L (set_val S : Hom E E))).
Proof.
move=> bounded Ax /approximate_tangent_planeE tangent.
have derivative y (Ay : A y) :
    has_norm_differential (inner_norm (IP n)) (inner_norm (IP m)) setT (L : X -> Y) y L.
  exact: (norm_differential_linear (inner_norm_real_norm (IP n)) (inner_norm_real_norm (IP m))
    (norm_full_domain_interior (inner_norm (IP n)) y) bounded).
apply: (@allard_2_8_6_a_tangent_jacobian R k n m A L (fun _ => L) derivative x _ Ax).2.
have [u [s [_ frame_s isometry_s values_s [factor_s fixed_s]]]] :=
  orthogonal_projector_frame_map (projection_grassmannP S).
rewrite {1}frame_s (jacobian_frame_projector_factor L isometry_s values_s).
apply: (@partial_exterior_isometric_chart_norm R k n m k (hom_of_linear s)
  (hom_comp L (hom_of_linear s)) _ isometry_s)=> v w.
rewrite partial_function_source_restrict_graph /partial_function_total /= tangent.
split.
- move=> [[y Sy] Lw].
  exists (inner_adjoint (IP k) (IP n) (@coordinate_basisP R k) s y).
  by rewrite -factor_s Sy.
- move=> [a [<- Lw]]; split=> //.
  by exists (s a); exact: fixed_s.
Qed.

End LinearTangentJacobian.
