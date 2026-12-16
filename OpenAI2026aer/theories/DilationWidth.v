(** OpenAI (2026), Corollary 2.8. Growth of the width in
    the majority assertion under a polynomial defect bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealPower RealPowerDivision RealPowerNaturalHausdorff
  RealPowerSuccessor RealPowerContinuity RealPowerHalfNatural RealPowerExponentOrder
  RealExponentialUP RealExponentialSealed RealExponentialLaws GeometricPowerBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DilationWidth.
Variables (R : realType) (D J d s C : R).
Local Notation pow := (@real_power R).

(** Source for [aer_dilation_error]: blueprint eq:lt:polynomial-dilation.
    Use the allowed upper bound for the normalised defect at t. *)
Definition aer_dilation_error (t : R) := D * pow t J * d.
Local Notation err := aer_dilation_error.

(** Source for [aer_dilation_width]: blueprint eq:lt:polynomial-dilation
    and lt:config. The working radius at t is t times s. *)
Definition aer_dilation_width (t : R) := C*(t*s)*Num.sqrt (err t).
Local Notation e := aer_dilation_width.
Hypotheses (Dn : 0 <= D) (jn : 0 <= J) (dn : 0 <= d)
  (sp : 0 < s) (cp : 0 < C).

(** Source for [aer_dilation_error_nonnegative]: blueprint
    eq:lt:polynomial-dilation. *)
Lemma aer_dilation_error_nonnegative t : 0 <= err t.
Proof. exact (mulr_ge0 (mulr_ge0 Dn (real_power_nonnegative t J)) dn). Qed.

(** Source for [aer_dilation_error_order]: blueprint
    eq:lt:polynomial-dilation. This includes the constant bound. *)
Lemma aer_dilation_error_order t w : 0 <= t -> t <= w -> err t <= err w.
Proof.
move=> tn tw.
apply: (ler_wpM2r dn); apply: (ler_wpM2l Dn).
case: (eqVneq J 0)=> [->|ne]; first by rewrite !real_power_zero_exponent.
by apply: (real_power_monotone tn tw); rewrite lt_neqAle eq_sym ne jn.
Qed.

(** Source for [aer_dilation_width_nonnegative]: blueprint
    eq:lt:polynomial-dilation. *)
Lemma aer_dilation_width_nonnegative t : 0 <= t -> 0 <= e t.
Proof.
by move=> tn; rewrite /e /aer_dilation_width !mulr_ge0 ?sqrtr_ge0 // ltW.
Qed.

(** Source for [aer_dilation_width_order]: blueprint
    eq:lt:polynomial-dilation. Compare widths at two radii. *)
Lemma aer_dilation_width_order t w :
  0 <= t -> t <= w -> e t <= e w.
Proof.
move=> tn tw.
have sn := ltW sp; have cn := ltW cp.
exact (ler_pM (mulr_ge0 cn (mulr_ge0 tn sn)) (sqrtr_ge0 _)
  (ler_wpM2l cn (ler_wpM2r sn tw)) (ler_wsqrtr (aer_dilation_error_order tn tw))).
Qed.

(** Source for [aer_dilation_width_half]: blueprint
    eq:lt:polynomial-dilation. The width at the preceding
    dyadic scale is at most half the present width. *)
Theorem aer_dilation_width_half t : 0 <= t -> 2*e (t/2) <= e t.
Proof.
move=> tn.
have hn : 0 <= t/2 by rewrite divr_ge0.
have le : t/2 <= t by rewrite ler_pdivrMr //; apply: ler_peMr=> //; rewrite ler1n.
have eq : 2*(C*(t/2*s)) = C*(t*s) by field.
rewrite /e /aer_dilation_width mulrA eq.
exact (ler_wpM2l (mulr_ge0 (ltW cp) (mulr_ge0 tn (ltW sp)))
  (ler_wsqrtr (aer_dilation_error_order hn le))).
Qed.
End DilationWidth.
