(** OpenAI (2026), Section 5.3.
    Integrate the multiplier error before fixing the
    size of the Gaussian body. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureSupport
  RadonMeasureUP RadonSupport SummableRealFunctionUP SummableRealArithmetic.
From OpenAI2026aer Require Import RealIntegrals IntegralCauchy ExcessGeometric
  ExcessGeometricTotal ExcessPointwise.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessIntegralError.
Variable R : realType.
Variables (m n : nat) (B d c : R).
Local Notation K := (@aer_excess_geometric_constant R n).

(** Source for [aer_excess_height_error]: blueprint
    eq:ex:moment-derivative and eq:ex:radial-bound.
    U is the moment, E the energy with quadratic weight,
    D the tilt, G the outer mass, Y the edge energy and
    T the mass on the cut-off transition. *)
Definition aer_excess_height_error (U E D G Y T : R) :=
  (2*d+K*B)*U+(d+K*B)*E+2*c*D+(11*n%:R+2)*G+
    K*B*(Y+T)+(m%:R+n%:R+2)*T.

Variables (X : choiceType) (mu : set X -> \bar R) (mm : is_measure mu).
Variables (s a : R) (g v j e b t w : X -> R).
Variables U E D G Y T : R.
Local Notation int f x := (is_measure_integral mu (real_total_integrand f) x%:E).
Local Notation price z := (@aer_excess_multiplier_error R m n s (g z)
  (v z) (j z) (e z) (b z) (t z) (w z) B d c).
Local Notation times y := (s^+2*(a*y)).

(** Source for [aer_excess_integral_error]: blueprint
    eq:ex:moment-derivative. Only the moment U has
    already been multiplied by a. *)
Theorem aer_excess_integral_error :
    int (fun z => a*(g z*v z)) U ->
    int (fun z => b z*e z) E -> int (fun z => g z*j z) D ->
    int w G -> int (fun z => t z*e z) Y -> int t T ->
    int (fun z => a*price z)
      (aer_excess_height_error U (times E) (times D) (times G) (times Y) (times T)).
Proof.
move=> iu ie id ig iy it.
have iE := real_total_integral_scale mm (s^+2) (real_total_integral_scale mm a ie).
have iD := real_total_integral_scale mm (s^+2) (real_total_integral_scale mm a id).
have iG := real_total_integral_scale mm (s^+2) (real_total_integral_scale mm a ig).
have iY := real_total_integral_scale mm (s^+2) (real_total_integral_scale mm a iy).
have iT := real_total_integral_scale mm (s^+2) (real_total_integral_scale mm a it).
have p := real_total_integral_add mm (real_total_integral_scale mm (2*d+K*B) iu)
  (real_total_integral_scale mm (d+K*B) iE).
have q := real_total_integral_add mm p (real_total_integral_scale mm (2*c) iD).
have r := real_total_integral_add mm q (real_total_integral_scale mm (11*n%:R+2) iG).
have h := real_total_integral_add mm r
  (real_total_integral_scale mm (K*B) (real_total_integral_add mm iY iT)).
have total := real_total_integral_add mm h
  (real_total_integral_scale mm (m%:R+n%:R+2) iT).
move: total; rewrite /aer_excess_height_error;
  congr (is_measure_integral _ (real_total_integrand _) _).
apply: funext=> z.
by rewrite aer_excess_multiplier_error_split; ring.
Qed.

(** Source for [aer_excess_height_error_zero]: blueprint
    eq:ex:moment-derivative. The moment itself need not vanish
    off the patch. Its Gaussian coefficient does vanish there. *)
Theorem aer_excess_height_error_zero z :
    g z = 0 -> b z = 0 -> t z = 0 -> w z = 0 -> price z = 0.
Proof.
by move=> g0 b0 t0 w0; rewrite aer_excess_multiplier_error_split g0 b0 t0 w0; ring.
Qed.
End ExcessIntegralError.
