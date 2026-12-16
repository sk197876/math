(** OpenAI (2026), Section 5.3 and Lemma 6.2.
    Remove the two stationarity integrals. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureSupport
  RadonMeasureUP RadonSupport SummableRealFunctionUP SummableRealArithmetic.
From OpenAI2026aer Require Import RealIntegrals IntegralCauchy.

From Federer Require Import StieltjesDistributionFunction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessIntegralBalance.
Variable R : realType.
Variables (X : topologicalType) (mu : set X -> \bar R)
  (mm : is_measure mu) (rm : is_radon_measure mu).
Variables (s a : R) (u v j h r g f i k p : X -> R).
Variables U V D H Z F B : R.
Local Notation int b x := (is_measure_integral mu (real_total_integrand b) x%:E).
Local Notation sc y := (s^+2*(a*y)).
Local Notation cost z := (10*s^+2*(g z*h z)+p z).
Local Notation tilt z := (2*(s^+2*(g z*j z))).
Local Notation E := (10*sc H+B).

Hypotheses (an : 0 <= a)
  (iu : int (fun z => a*(g z*u z)) U)
  (iv : int (fun z => a*v z) V)
  (id : int (fun z => g z*j z) D)
  (ih : int (fun z => g z*h z) H)
  (iz : int (fun z => g z*r z) Z)
  (if0 : int (fun z => a*f z) F)
  (ii : int i 0) (ik : int k 0)
  (ip : int (fun z => a* p z) B).
Hypothesis bounds : forall z, measure_support mu z ->
    v z+(i z+s^+2*k z) <= tilt z+10*s^+2*(g z*h z)+p z /\
    tilt z <= 2*s^+2*f z+s^+2*k z+10*s^+2*(g z*h z)+p z.
Hypothesis mixed : forall z w,
  4*w*s^+2*(a*f z) <= s^+2*(a*g z*r z)+4*w^+2*(a*g z*u z).

(** Source for [aer_excess_height_balances]: blueprint
    eq:ex:moment-derivative, eq:ex:radial-bound and
    eq:pk:flux-lower. Use the same error B for the derivative
    of the height moment and the lower bound for the flux. *)
Theorem aer_excess_height_balances :
    [ /\ V <= 2*sc D + E,
      2*sc D <= 2*s^+2*F + E &
      forall w, 4*w*s^+2*F <= sc Z + 4*w^+2*U ].
Proof.
have ss := real_total_integral_scale mm (s^+2) ik.
have left := real_total_integral_add mm iv
  (real_total_integral_scale mm a (real_total_integral_add mm ii ss)).
have right := real_total_integral_add mm (real_total_integral_scale mm (2*s^+2) if0)
  (real_total_integral_scale mm a ss).
rewrite !mulr0 !add0r mulr0 addr0 in left.
rewrite !mulr0 addr0 in right.
have dir := real_total_integral_scale mm 2
  (real_total_integral_scale mm (s^+2) (real_total_integral_scale mm a id)).
have cost0 := real_total_integral_add mm (real_total_integral_scale mm 10
  (real_total_integral_scale mm (s^+2) (real_total_integral_scale mm a ih))) ip.
have src := radon_support_complement_null mm rm.
split.
- apply: (aer_real_integral_le_ae mm left (real_total_integral_add mm dir cost0)).
  apply: (@measure_almost_everywhere_mono R X mu mm (measure_support mu) _ _ src)=> z sz.
  rewrite /=.
  apply: (le_trans _ (le_trans (ler_wpM2l an (@bounds z sz).1) _));
    by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
- apply: (aer_real_integral_le_ae mm dir (real_total_integral_add mm right cost0)).
  apply: (@measure_almost_everywhere_mono R X mu mm (measure_support mu) _ _ src)=> z sz.
  rewrite /=.
  apply: (le_trans _ (le_trans (ler_wpM2l an (@bounds z sz).2) _));
    by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
move=> w.
apply: (real_total_integral_le mm (real_total_integral_scale mm (4*w*s^+2) if0)
  (real_total_integral_add mm
    (real_total_integral_scale mm (s^+2) (real_total_integral_scale mm a iz))
    (real_total_integral_scale mm (4*w^+2) iu)))=> z.
by rewrite [a*(g z*r z)]mulrA [a*(g z*u z)]mulrA; exact (mixed z w).
Qed.
End ExcessIntegralBalance.
