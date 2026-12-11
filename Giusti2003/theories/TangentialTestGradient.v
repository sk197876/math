(** Giusti (2003), section 8.4, p. 274, Proposition 10.1, pp. 350–351,
    and Theorem 10.3, p. 352. The actual derivative of the tangential
    test is the backward quotient of the gradient of the squared
    cut-off times the forward quotient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness RealNormUP NormDifferentialUP NormOpenDomainLaws NormClassOneUP
  NormHigherCurveDerivativeUP Hom CurrentMapDifferential DifferenceQuotientBasics.
From Giusti2003 Require Import TangentialDifferenceTest DifferenceQuotientCutoffEnergy.
Import GRing.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TangentialTestGradient.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m.+1).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m.+1).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation hNX := (inner_norm_real_norm hX).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Variables (u : X -> Y) (D : X -> Hom X Y).
Variables (zeta : X -> R^o) (J : X -> Hom X R^o).
Hypotheses (hU : is_norm_class_one_field NX NY setT u D)
  (hZ : is_norm_class_one_field NX NS setT zeta J).
Variables (e : X) (t : R).
Local Notation d f := (difference_quotient_dir f e t).
Local Notation V := (fun x => (zeta x)^+2 *: d u x).
Local Notation P := (fun x => (zeta x)^+2 *: d D x+(2*zeta x)*:
  hom_comp (@scalar_coefficient_linear_map R Y (d u x)) (J x)).

Theorem giusti_10_3_tangential_test_gradient x :
  @current_map_differential R m.+1 k setT (giusti_10_3_tangential_test e zeta u t) x =
  difference_quotient_dir P e (-t) x.
Proof.
have hFull y (_ : setT y) := @norm_full_domain_interior R X NX y.
have hQuot := @difference_quotient_dir_class_one R X Y NX NY hNX hNY setT setT u e t D
  hU hFull (fun _ _ => Logic.I) (fun _ _ => Logic.I).
have hQ y : has_norm_differential NX NY setT (d u) y (d D y).
  exact: (@norm_class_one_differential R X Y NX NY setT _ _ hQuot y Logic.I).
have hCut y : has_norm_differential NX NY setT V y (P y).
  apply: (@giusti_10_1_squared_cutoff_differential R X Y NX NY hNX hNY setT zeta
    (d u) y (J y) (d D y)).
  - exact: (@norm_class_one_differential R X R^o NX NS setT zeta J hZ y Logic.I).
  exact: hQ.
apply: current_map_differential_unique.
exact (@difference_quotient_dir_differential R X Y NX NY hNX hNY
  setT setT V e x (-t) (P (x+(-t)*:e)) (P x) (hFull x Logic.I)
    (fun _ _ => Logic.I) (fun _ _ => Logic.I) (hCut _) (hCut _)).
Qed.
End TangentialTestGradient.
