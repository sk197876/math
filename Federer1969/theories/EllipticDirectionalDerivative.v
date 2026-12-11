(** Federer (1969), 5.2.5, p. 539. Each directional
    derivative of a smooth map on the ball is smooth
    on the same domain. For a test function it
    retains the original compact support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness NormDifferentialUP
  NormRegularity NormRegularityDerivativeField NormRegularityLinearMaps
  NormRegularityOperations
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne ContinuousMultilinearNorm
  SmoothDirectionalEvaluation CurrentMapDifferential
  EllipticSystemForms EllipticTestExtension EllipticTestGradient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticDirectionalDerivative.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Variable U : set X.
Variable v : X.

(** Source for [elliptic_directional_derivative]: Federer
    5.2.5, p. 539, evaluation of the original first
    differential in a fixed direction, extended by zero
    off the open domain. *)
Definition elliptic_directional_derivative (f : X -> Y) (x : X) : Y :=
  if pselect (U x) then @current_map_differential R m k U f x v else 0.

(** Source for [elliptic_directional_derivativeE]: Federer
    5.2.5, p. 539. Within its original domain the
    derivative evaluates the actual differential. *)
Lemma elliptic_directional_derivativeE (f : X -> Y) x :
  U x -> elliptic_directional_derivative f x = @current_map_differential R m k U f x v.
Proof. by move=> hx; rewrite /elliptic_directional_derivative; case: pselect. Qed.

(** Source for [elliptic_directional_derivative_smooth]:
    Federer 5.2.5, p. 539. Passing from class (i+1)
    to class i uses the derivative-field result of
    3.1.11, p. 221, on the actual domain. *)
Theorem elliptic_directional_derivative_smooth (f : X -> Y) :
  norm_class_all_orders GX GY U f ->
  norm_class_all_orders GX GY U (elliptic_directional_derivative f).
Proof.
move=> hf i.
pose Z := @ContinuousMultilinear.space R 1%N X Y NX NY GX GY.
pose ev := @ContinuousMultilinear.evaluation R 1%N X Y NX NY GX GY.
pose ZN := @ContinuousMultilinear.norm R 1%N X Y NX NY GX GY.
pose hZ := @ContinuousMultilinear.laws R 1%N X Y NX NY GX GY.
pose hZN := continuous_multilinear_norm_is_norm GY hZ.
have [G [hG hActual]] := @norm_class_derivative_field R X Y NX NY GX GY U f i (hf i.+1).
have hField := @norm_class_postcompose_linear R X Z Y NX ZN NY GX hZN GY
  U G (ev [ffun _ : 'I_1 => v]) i
  (@first_derivative_directional_evaluation_bound R X Y NX NY GX GY v) hG.
apply: (norm_class_domain_agreement _ hField)=> x hx.
rewrite (@elliptic_directional_derivativeE f x hx).
rewrite (current_map_differential_unique (@hActual x hx)).
reflexivity.
Qed.

(** Source for [elliptic_directional_derivative_test]:
    Federer 5.2.5, p. 539. Differentiating a smooth
    compactly supported test leaves its support inside
    the same compact subset of U. *)
Theorem elliptic_directional_derivative_test (theta : X -> Y) :
  is_elliptic_system_test U theta ->
  is_elliptic_system_test U (elliptic_directional_derivative theta).
Proof.
move=> hTheta.
have hSame := (elliptic_test_restricted_gradient hTheta).1.
have [ht [K [hK [hKU hOff]]]] := hTheta.
split; first exact: elliptic_directional_derivative_smooth.
exists K; split=> //; split=> // x hx.
case: (pselect (U x))=> hu; last by rewrite /elliptic_directional_derivative; case: pselect.
rewrite (@elliptic_directional_derivativeE theta x hu).
rewrite -(hSame x hu).
by rewrite (@elliptic_test_gradient_support R m k theta K hK hOff x hx) hom_zeroE.
Qed.
End EllipticDirectionalDerivative.
