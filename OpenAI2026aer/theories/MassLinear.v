(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    Linear combinations of finite tests of the signed mass. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction.
From Federer Require Import MeasureIntegralUniqueness MeasureSubsetIntegral
  RealSubsetIntegralGraph MeasurePushforward.
From OpenAI2026aer Require Import MassExcess.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MassLinear.
Variables (R : realType) (X : choiceType) (S : set X) (nu H : set X -> \bar R).
Variable Q : R.
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation mass := (aer_mass_excess S nu H Q).
Hypotheses (mn : is_measure nu) (mh : is_measure H).

(** Source for [aer_restricted_real]: blueprint st:measures.
    Extend the integrand by zero from the reference surface. *)
Definition aer_restricted_real (f : X -> R) x := if `[<S x>] then f x else 0.

(** Source for [aer_restricted_integral]: blueprint st:measures,
    the reference term of the mass excess. *)
Lemma aer_restricted_integral f a :
  is_measure_subset_integral H S (real_total_integrand f) a%:E <->
  int H (aer_restricted_real f) a.
Proof.
apply: real_subset_integral_total=> x sx.
- by rewrite /aer_restricted_real (asboolT sx).
by rewrite /aer_restricted_real; case: asboolP.
Qed.

(** Source for [aer_mass_linear]: blueprint in:frequency,
    eq:in:horizontalidentity. *)
Theorem aer_mass_linear (f g : X -> R) (a b c d : R) :
  mass f a -> mass g b ->
  mass (fun x => c*f x+d*g x) (c*a+d*b).
Proof.
move=> [u [v [iu iv ->]]] [w [y [iw iy ->]]].
exists (c*u+d*w),(c*v+d*y); split; last by ring.
- exact: (real_total_integral_add mn (real_total_integral_scale mn c iu)
    (real_total_integral_scale mn d iw)).
apply: (aer_restricted_integral _ _).2.
have z := real_total_integral_add mh
  (real_total_integral_scale mh c (proj1 (aer_restricted_integral _ _) iv))
  (real_total_integral_scale mh d (proj1 (aer_restricted_integral _ _) iy)).
move: z; congr (is_measure_integral _ (real_total_integrand _) _).
apply: funext=> x; rewrite /aer_restricted_real; case: asboolP=> // _.
by rewrite !mulr0 addr0.
Qed.

(** Source for [aer_radial_mass_identity]: blueprint in:frequency,
    eq:in:horizontalidentity. The second test is the derivative
    of the weight multiplied by the square of the radius. *)
Theorem aer_radial_mass_identity (f g j : X -> R) (A B M dA m : R) :
  mass f A -> mass g M -> mass (fun x => f x*(j x-m)) B ->
  dA = (2-m)*A + M ->
  mass (fun x => g x - f x*j x) (dA-2*A-B).
Proof.
move=> ha hm hb ->.
have sub := aer_mass_linear 1 (-m) hm ha.
have total := aer_mass_linear 1 (-1) sub hb.
have same : (fun x => g x - f x*j x) =
    (fun x => 1*(1*g x + -m*f x) + -1*(f x*(j x-m))).
  by apply: funext=> x; ring.
rewrite same; move: total; congr (mass _ _); ring.
Qed.
End MassLinear.
