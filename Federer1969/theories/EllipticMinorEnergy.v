(** Federer (1969), 5.2.3, p. 536: the example pairs a
    coefficient with an integrated minor that vanishes for
    every constant coefficient, while a variable coefficient
    makes the same energy strictly negative. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal lra ring.
From Federer Require Import Hom InnerProductUP InnerNorm SymmetricForms EllipticSystemForms
  EllipticMinorForm MeasureUP MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section MinorEnergy.
Variable R : realType.
Variable X : choiceType.
Variable V : lmodType R.
Variable I : V -> V -> R.
Hypothesis hI : is_inner_product I.
Variables a b c d : Hom V R^o.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable Dalpha : X -> V.
Local Notation N := (inner_norm hI).
Local Notation minor := (elliptic_quadratic_minor a b c d).
Local Notation beta := (fun x => minor (Dalpha x)).
Local Notation int := (fun (f : X -> R) (a : R) =>
  is_measure_integral mu (real_total_integrand f) a%:E).

(** Source for [elliptic_minor_energy_sign]: the coefficients
    in Federer 5.2.3, p. 536, with gamma greater than the
    energy of alpha divided by twice the positive norm
    square of the minor. The input null-integral identity is
    the integration-by-parts step for compact gradients. *)
Theorem elliptic_minor_energy_sign (A : X -> S_m V R^o 2) (e p gamma : R) :
  (forall x v, elliptic_form_value (A x) v v = N v^+2 - 2*(gamma*beta x)*minor v) ->
  int (fun x => (N (Dalpha x)) ^+ 2) e ->
  int (fun x => (beta x) ^+ 2) p ->
  0 < p -> e / (2 * p) < gamma ->
  (forall y (G : X -> V) w,
      int (fun x => (N (G x)) ^+ 2) w ->
      int (fun x => minor (G x)) 0 ->
      int (fun x => elliptic_form_value (A y) (G x) (G x)) w) /\
    int (fun x => elliptic_form_value (A x) (Dalpha x) (Dalpha x))
      (e - 2 * gamma * p) /\
    e - 2 * gamma * p < 0.
Proof.
move=> hA hE hP hp hGamma.
split.
- move=> y G w hW hG.
  have hSum := real_total_integral_add hm hW
    (real_total_integral_scale hm (- (2 * (gamma * beta y))) hG).
  rewrite mulr0 addr0 in hSum.
  have hEq : (fun x => elliptic_form_value (A y) (G x) (G x)) =
      (fun x => (N (G x)) ^+ 2 + - (2 * (gamma * beta y)) * minor (G x)).
    apply: funext=> x; rewrite hA; ring.
  by rewrite hEq.
split.
- have hSum := real_total_integral_add hm hE
    (real_total_integral_scale hm (- (2 * gamma)) hP).
  have hEq : (fun x => elliptic_form_value (A x) (Dalpha x) (Dalpha x)) =
      (fun x => (N (Dalpha x)) ^+ 2 + - (2 * gamma) * beta x ^+ 2).
    apply: funext=> x; rewrite hA; ring.
  rewrite hEq.
  by rewrite mulNr in hSum.
have hPos : 0 < 2 * p by apply: mulr_gt0 hp; rewrite ltr0n.
rewrite ltr_pdivrMr // in hGamma.
nra.
Qed.
End MinorEnergy.
