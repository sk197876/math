(** Federer (1969), 4.1.31, p. 390:
    independent all-test specification of the
    printed derivative-integral planar one-current.
    The derivative is the actual earlier
    second-direction test derivative. No existence,
    boundary or support law is assumed. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorPowers AlternatingPairing CurrentSpaces CurrentEvaluation
  CurrentDirectionalDerivative PlanarNonflatGeometry LebesgueScalarMeasure
  MeasureIntegralUniqueness MeasureSubsetIntegral SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section PlanarNonflatSpecification.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation X := (R_n R 2%N).
Local Notation U := (fun _ : X => True).
Local Notation hU := (@planar_nonflat_domain_open R).
Local Notation C := (@current_space R h2 2%N U hU 1%N).
Local Notation DT := (@current_test_space R h2 2%N U hU 1%N).
Local Notation ev := (@current_test_value R h2 2%N U hU 1%N).
Local Notation action := (@current_value R h2 2%N U hU 1%N).
Local Notation e1 := (@planar_nonflat_first_vector R).
Local Notation e2 := (@planar_nonflat_second_vector R).
Local Notation D2 := (@current_test_directional_derivative R h2 2%N 1%N U hU e2).
Local Notation v1 := (exterior_first_inclusion X e1).
Local Notation v2 := (exterior_first_inclusion X e2).

(** Source for [is_planar_nonflat_current]: the
    literal original action
    Gamma(alpha)=integral <e1,D2 alpha(t,0)>
    minus <e2,alpha(1,0)> plus <e2,alpha(0,0)>.
    The equation specifies the genuine scalar
    integral without choosing an integral value.
    See Federer 4.1.31, p. 390. *)
Definition is_planar_nonflat_current (T : C) : Prop :=
  forall phi : DT,
    is_measure_subset_integral (@lebesgue_scalar_measure R) `[0,1]
      (real_total_integrand (fun t => pairing v1
        (ev (D2 phi) (@planar_nonflat_axis_point R t))))
      ((action T phi+pairing v2 (ev phi e1)-pairing v2 (ev phi 0))%R)%:E.

(** Source for [planar_nonflat_current_unique]: the
    printed action determines the actual current
    on every original compact test.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_current_unique (T S : C) :
  is_planar_nonflat_current T -> is_planar_nonflat_current S -> T=S.
Proof.
move=> hT hS; apply: (@current_values_extensional R h2 2%N 1%N U hU)=> phi.
have h := EFin_inj (measure_integral_unique (hT phi) (hS phi)); by lra.
Qed.
End PlanarNonflatSpecification.
