(** Santilli (2019), proof of Theorem 5.6. Retain the
    Hölder exponent when the chart projection is transverse
    to the approximate tangent plane. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness GrassmannSubspaces ModuleQuotient SubspaceCarrier
  EuclideanRectangularAdjoint LipschitzUP EuclideanLebesgueDimensions HausdorffMeasure
  MeasureUP MeasureRestriction MeasureApproximateTangentUP MeasurableFunctionUP PartialFunctionBasic.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces.
From Santilli2019d Require Import ApproximateSetDifferentiability ApproximateFunctionDifferentiability
  ApproximateModelTangent.
From MK2 Require Import Section8LemmaSetting SetToFunctionHolder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SetToFunctionHolderTangent.
Variables (R : realType) (m l k : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation GA := (projection_grassmann R n m).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation H := (@hausdorff_measure R (X n) m).
Variables (S : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (A : set (X m)) (D : set (X n)) (f : E m -> E l) (x : X m) (Lip alpha : R).
Local Notation F := (fun y : X m => (j y+i (f y):X n)).
Local Notation a := (F x).
Local Notation T := (measure_approximate_tangent_cone (hN n) (measure_restrict H D) m a).

Theorem mk2_10_12_holder_approximate_differentiability_from_set :
  (0 < l)%N -> 0 < alpha < 1 -> mk2_8_2_projections S p q ->
  measure_measurable L A -> measure_measurable H D ->
  is_measure_measurable_function L (partial_function_total (f : X m -> X l)) ->
  is_metric_lipschitz_bound A (f : X m -> X l) Lip -> A x -> F @` A `<=` D ->
  @santilli_3_8_at_dimension R n m k alpha D a ->
  (forall z, T z -> p z = 0 -> z = 0) ->
  @santilli_2_3_density_zero R m (~` A) x ->
  @santilli_2_3_approximately_differentiable R m l A f x k alpha.
Proof.
move=> l0 alpha_range frame measurable_A measurable_D measurable_f lip Ax contained
  [m0 [k0 [_ [P [m_n [model candidate]]]]]] transverse density.
have plane := @santilli_3_14_model_plane_is_approximate_tangent R n m P m_n D a k alpha model m0 k0 candidate.
have ker_plane z : (set_val P : Hom (E n) (E n)) z = z -> p z = 0 -> z = 0.
  move=> fixed kernel; apply: transverse kernel.
  rewrite plane; apply/(orthogonal_projector_imageE (projection_grassmannP P) z).
  by exists z.
exact: (@mk2_10_12_holder_from_sets_to_functions R m l k S P p q A D f x Lip alpha m0 l0 k0 alpha_range
  frame measurable_A measurable_D measurable_f lip Ax contained ker_plane
  (ex_intro _ m_n (ex_intro _ model candidate)) density).
Qed.

End SetToFunctionHolderTangent.
