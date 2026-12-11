(** Federer (1969), 4.1.31(2), p. 390:
    every nonempty relatively open orienting
    patch has positive H^m measure.
    Apply the existing coordinate theorem
    from 3.2.33, p. 270, at
    a point of the patch. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric InnerNorm InnerMetric
  InnerNormTopologyAdapters HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanSubmanifoldUP SubmanifoldCoordinateSystems
  NormCoordinateSystemUP CoordinateRelativeOpenMass HausdorffMeasure
  MeasureUP MeasureAlmostBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [submanifold_relative_open_hausdorff_nonzero]:
    the positive-measure sentence preceding
    the overlap conclusion in 4.1.31(2),
    p. 390. The containing manifold
    may have infinite global measure,
    and no compactness premise is added. *)
Theorem submanifold_relative_open_hausdorff_nonzero (R : realType) n m
    (B O : set (R_n R n)) a :
  @is_euclidean_submanifold R n m 1 B ->
  @open (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))) O ->
  B a -> O a ->
  @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m
    (B `&` O) <> 0%E.
Proof.
move=> hB hO hBa hOa hNull.
have [T [V [phi [psi [hTa hCoordinates]]]]] :=
  @submanifold_coordinate_system_exists R n m 1 B hB a hBa.
have hOpenInner := (inner_norm_openP (@euclidean_inner_productP R n) O).2 hO.
have hPiece := @coordinate_relative_open_nonnull R n m B T V phi psi O a
  hCoordinates hOpenInner hBa hTa hOa.
apply: hPiece.
apply: (measure_null_subset (@hausdorff_measure_is_measure R
  (inner_metric_space (@euclidean_inner_productP R n)) m) _ hNull).
by move=> x [[hBx _] hOx]; split.
Qed.
