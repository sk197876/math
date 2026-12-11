(** Federer (1969), 4.1.31(2), p.390:
    absorb the sign of a local real
    multiplicity into its original orienting field.
    This supporting action law is valid for
    every scalar and every actual oriented
    Hausdorff integral current. *)
From mathcomp Require Import boolp all_boot all_order all_algebra
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing CurrentCoefficientNorms
  CurrentSpaces SubmanifoldOrientationCurrentUP HausdorffMeasure
  OpenSubspaceMeasure SubspaceBorelRegularMeasure MeasureUP MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_orientation_current_action_scale]:
    the same scalar multiplies the original
    relative Hausdorff integrand and actual
    current action. No finiteness of the
    entire manifold is used or inferred.
    See Federer 4.1.31(2), p. 390. *)
Theorem submanifold_orientation_current_action_scale
    (R : realType) (h2 : (1+1:R)!=0) n m
    (U : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (B : set (R_n R n))
    (eta : set_type (B : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (P : @current_space R h2 n U hU m) (c : R) :
  @is_submanifold_orientation_current R h2 n m U hU B eta P ->
  @is_submanifold_orientation_current R h2 n m U hU B
    (fun q=>c*:eta q) (c*:P).
Proof.
move=> hP alpha.
pose X := R_n R n.
pose XT := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)).
pose BT := [the topologicalType of set_type (B : set XT)].
pose H := @hausdorff_measure R XT m.
pose tau := @open_subspace_measure R XT B H.
have hTau := @subspace_image_measure_laws R XT B H
  (@hausdorff_measure_is_measure R XT m).
pose f := fun q : BT=>pairing (eta q)
  (@current_test_value R h2 n U hU m alpha (set_val q)).
pose value := @current_value R h2 n U hU m.
have hScaled := @real_total_integral_scale R BT tau hTau f (value P alpha) c (hP alpha).
have hFunction :
    (fun q : BT=>pairing (c*:eta q)
      (@current_test_value R h2 n U hU m alpha (set_val q)))=
    (fun q=>c*f q).
  apply: funext=> q; rewrite /f (bilZl (@pairing_bilinear R X R^o m)).
  reflexivity.
rewrite /is_submanifold_oriented_integral hFunction
  (linZ (hom_linear value)) hom_scaleE.
exact: hScaled.
Qed.
