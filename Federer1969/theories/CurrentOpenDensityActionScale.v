(** Federer (1969), 4.1.7, p. 356:
    scalar multiplication of the literal
    current density action, used for
    the negative middle-face orientation in
    4.1.31, p. 391. Integral values
    follow the earlier finite real
    homogeneity law. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal.
From Federer Require Import Hom TensorUP Bilinear RealNormUP NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing CurrentSpaces
  CurrentPointEvaluation CurrentOpenDensityActionUP MeasureUP MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

(** Source for [open_current_density_scale_action]:
    scaling the original density scales
    its actual current, 4.1.7,
    p. 356, supporting the sign
    in the half-box computation of
    4.1.31, p. 391. *)
Theorem open_current_density_scale_action
    (R : realType) (h2 : (1+1:R)!=0) n m
    (U : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (mu : set (R_n R n)->\bar R) (hMu : is_measure mu)
    (xi : R_n R n->exterior_power (R_n R n) m)
    (T : @current_space R h2 n U hU m) c :
  @is_open_current_density_action R h2 n m U hU mu xi T ->
  @is_open_current_density_action R h2 n m U hU mu
    (fun x=>c*:xi x) (c*:T).
Proof.
move=> hAction phi.
have hIntegral := @real_total_integral_scale R (R_n R n) mu hMu
  (fun x=>pairing (xi x) (@current_test_value R h2 n U hU m phi x))
  (@current_value R h2 n U hU m T phi) c (hAction phi).
have hFunction : (fun x=>c*pairing (xi x)
    (@current_test_value R h2 n U hU m phi x))=
    (fun x=>pairing (c*:xi x) (@current_test_value R h2 n U hU m phi x)).
  apply: funext=> x; by rewrite /pairing linearZ.
rewrite hFunction in hIntegral.
rewrite current_value_scale; exact: hIntegral.
Qed.
