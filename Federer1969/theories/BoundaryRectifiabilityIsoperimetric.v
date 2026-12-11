(** Federer (1969), 4.2.10, p. 408: the statement of the
    isoperimetric inequality, as a proposition to be assumed by
    the conditional proof of 4.2.15, pp. 411–413, and discharged
    later by the proof of 4.2.10 from the deformation theorem
    4.2.9, p. 406.  Nothing is proved here about the statement;
    the file only fixes its exact form.

    Printed 4.2.10: if T is in I_m(R^n) with boundary T = 0,
    then there exists S in I_(m+1)(R^n) with boundary S = T and
    M(S)^(m/(m+1)) <= gamma M(T), where gamma = 2 n^(2m+2) is the
    constant of 4.2.9.

    Federer defines the boundary only in positive degree (4.1.7,
    p. 356), so the hypothesis boundary T = 0 has a meaning only
    for m > 0; the statement in degree zero is recorded as the
    trivial proposition.  The constant is a parameter of
    [isoperimetric_inequality_with_constant]; the printed
    statement is its instance with gamma = 2 n^(2m+2). *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentBoundary CurrentMassSealed IntegralCurrentClassesUP
  RealPower ExtendedPositivePower.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section IsoperimetricStatement.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation U := (fun _ : X => True).

(** Source for [isoperimetric_inequality_with_constant]: the
    assertion of Federer 4.2.10, p. 408, in degree m = j + 1
    and with an arbitrary constant c in place of gamma.  The
    currents are those of the whole space R^n; every proof of the
    open-set condition is allowed. *)
Definition isoperimetric_inequality_with_constant (c : R) (j : nat) : Prop :=
  forall (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (T : @current_space R h2 n U hU j.+1),
  @is_integral_current R h2 n U hU j.+1 T ->
  @current_boundary R h2 n j U hU T = 0 ->
  exists S : @current_space R h2 n U hU j.+2,
    @is_integral_current R h2 n U hU j.+2 S /\
    @current_boundary R h2 n j.+1 U hU S = T /\
    (extended_positive_power (@CurrentMass.value R h2 n j.+2 U hU S)
        (j.+1%:R / j.+2%:R) <=
      c%:E * @CurrentMass.value R h2 n j.+1 U hU T)%E.

(** Source for [isoperimetric_4_2_10_constant]: the constant
    gamma = 2 n^(2m+2) of Federer 4.2.9, p. 406, used in 4.2.10,
    p. 408, for currents of degree m. *)
Definition isoperimetric_4_2_10_constant (m : nat) : R :=
  2 * (n%:R) ^+ (2 * m + 2).

(** Source for [isoperimetric_4_2_10_statement]: the printed
    assertion of Federer 4.2.10, p. 408, for integral currents of
    degree m in R^n with gamma = 2 n^(2m+2).  Degree zero carries
    no assertion, because the boundary of a zero-dimensional
    current is not defined (4.1.7, p. 356). *)
Definition isoperimetric_4_2_10_statement (m : nat) : Prop :=
  match m with
  | 0%N => True
  | j.+1 => isoperimetric_inequality_with_constant
      (isoperimetric_4_2_10_constant j.+1) j
  end.
End IsoperimetricStatement.
