(** OpenAI (2026), Lemma 4.1. Integration with respect to the
    scale variable. For continuous functions we use Federer's
    identification of the Stieltjes and Lebesgue integrals. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve CurveArcLength
  StieltjesIntegral StieltjesMonotone LebesgueContinuousDegenerateIntegral
  RealSegmentIntegralDifference SummableRealFunctionUP MeasureSubsetIntegral
  LebesgueScalarMeasure.
From OpenAI2026aer Require Import InwardCalculus ContactAction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section Interval.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).

(** Source for [aer_contact_integral]: blueprint ct:contact.
    The integrator is the identity on the real line. *)
Definition aer_contact_integral (a b : R) (f : R -> R) :=
  stieltjes_integral (fun t : R => t) f a b.

Local Notation I := aer_contact_integral.

Local Lemma variation :
    curve_locally_finite_variation ((fun x : R => x) : R -> line).
Proof. apply: monotone_locally_finite_variation; by move=> x y le. Qed.

(** Source for [aer_contact_integral_value]: blueprint ct:contact.
    This is the Lebesgue integral over the closed interval. *)
Lemma aer_contact_integral_value (a b : R) (f : line -> line) :
    a <= b -> continuous f ->
    is_measure_subset_integral (@lebesgue_scalar_measure R) `[a,b]
      (real_total_integrand f) (I a b f)%:E.
Proof.
move=> ab cf.
exact: lebesgue_continuous_segment_integral_including_diagonal cf ab.
Qed.

(** Source for [aer_contact_integral_cat]: blueprint ct:contact.
    Adjacent intervals add, including intervals of length zero. *)
Lemma aer_contact_integral_cat (a b c : R) (f : line -> line) :
    a <= b -> b <= c -> continuous f -> I a b f + I b c f = I a c f.
Proof.
move=> ab bc cf.
exact (@stieltjes_integral_cat R _ variation f a b c cf ab bc).
Qed.

(** Source for [aer_contact_integral_order]: blueprint ct:contact.
    A two-sided pointwise bound on the interval gives the
    corresponding two-sided bound for the integral. *)
Lemma aer_contact_integral_order (a b l u : R) (f : line -> line) :
    a <= b -> continuous f -> (forall t, a <= t <= b -> l <= f t <= u) ->
    l * (b-a) <= I a b f <= u * (b-a).
Proof.
move=> ab cf bounds.
have mono : forall x y : R, x <= y -> x <= y by [].
apply/andP; split.
- apply: (@stieltjes_integral_lower_bound R _ variation mono f l a b cf ab).
  move=> t ht; exact: (andP (bounds t ht)).1.
- apply: (@stieltjes_integral_upper_bound R _ variation mono f u a b cf ab).
  move=> t ht; exact: (andP (bounds t ht)).2.
Qed.

(** Source for [aer_contact_interval_action]: blueprint ct:contact.
    The integral over a closed interval is a bounded linear
    functional with bound the length of the interval. *)
Theorem aer_contact_interval_action (a b : R) :
    a <= b ->
    @aer_contact_action R line `[a,b] (I a b) (b-a).
Proof.
move=> ab; constructor; first by rewrite subr_ge0.
- move=> f g cf cg.
  apply: (@stieltjes_integral_add R _ variation f g a b cf cg _ ab).
  move=> t; exact (@continuousD R R^o line f g t (cf t) (cg t)).
- move=> c f cf.
  apply: (@stieltjes_integral_scale R _ variation c f a b cf _ ab).
  move=> t; apply: (@continuousM R line (fun _ => c) f t); last exact: cf.
  exact: cvg_cst.
- move=> f e cf _ le.
  have h t : a <= t <= b -> -e <= f t <= e.
    by move=> ht; rewrite -ler_norml; apply: le; rewrite /= in_itv.
  have order := @aer_contact_integral_order a b (-e) e f ab cf h.
  by rewrite mulNr [e * _]mulrC -ler_norml in order.
Qed.

(** Source for [aer_contact_integral_self]: blueprint ct:contact.
    The integral over a singleton vanishes. *)
Lemma aer_contact_integral_self (a : R) (f : line -> line) :
    continuous f -> I a a f = 0.
Proof.
move=> cf.
have eq := @aer_contact_integral_cat a a a f (lexx _) (lexx _) cf.
by lra.
Qed.
End Interval.
