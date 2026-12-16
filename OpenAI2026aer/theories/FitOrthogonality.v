(** OpenAI (2026), Lemma 7.1. Orthogonality of the integer frequencies *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal topology set_interval normedtype ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From Federer Require Import RealTrigonometryUP CircularTrigonometryUP
  CircularTrigonometrySealed ComplexScalarCoordinateBounds.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import ContactAction ContactInterval ContactPrimitive
  FitPhase FitCurve FitContinuous FitIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports.

Section FitOrthogonality.
Variable R : realType.
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation ii := (ComplexScalars.ii R).
Local Notation N := (@complex_modulus R).
Local Notation re := (@ComplexScalars.re R).
Local Notation im := (@ComplexScalars.im R).
Local Notation law := (ComplexScalars.laws R).
Local Notation S := (@CircularTrigonometry.sine R).
Local Notation K := (@CircularTrigonometry.cosine R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation trig := (@CircularTrigonometry.laws R).
Local Notation basic := (circular_trig_basic trig).
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Local Notation c := (@aer_fit_complex R).
Local Notation P := (@aer_fit_phase R).
Local Notation ct := (@aer_fit_continuous R).
Local Notation dc := (@aer_fit_derivative R).
Local Notation sc f := (continuous (f : line -> line)).
Local Notation len := (pi+pi).
Local Notation up := (pi+len).
Local Notation J := (@aer_fit_integral R pi up).
Local Notation pp := (real_trigonometry_pi_positive basic).

(** Source for [aer_fit_period_order]: blueprint eq:ce:inverse.
    Use a positive interval of length two half periods. *)
Lemma aer_fit_period_order : pi <= up.
Proof. by rewrite lerDl addr_ge0 ?(ltW pp). Qed.

(** Source for [aer_fit_integral_finite]: blueprint eq:ce:inverse.
    Integrate a finite sum of continuous functions term by term. *)
Lemma aer_fit_integral_finite (I : choiceType) (A : {fset I}) (f : I -> R -> C) :
  (forall i, i \in A -> ct (f i)) ->
  J (fun t => \sum_(i <- A) f i t) = \sum_(i <- A) J (f i).
Proof.
elim/fset1U_rect: A=> [|i A out ih] hx.
- have same : (fun t => \sum_(i <- fset0) f i t) = (fun _ => 0)
    by apply: funext=> t; rewrite big_seq_fset0.
  by rewrite same big_seq_fset0 (aer_fit_integral_constant aer_fit_period_order) mulr0.
have cs j (hj : j \in A) := hx j (fsubsetP (fsubsetU1 i A) j hj).
have ci := hx _ (fset1U1 _ _).
have sum := aer_fit_continuous_finite cs.
have same : (fun t => \sum_(j <- i |` A) f j t) =
    (fun t => f i t+ \sum_(j <- A) f j t).
  by apply: funext=> t; rewrite big_fsetU1.
rewrite same big_fsetU1 // -(ih cs).
exact (aer_fit_integral_add aer_fit_period_order ci sum).
Qed.

(** Source for [aer_fit_integral_ordinal]: blueprint eq:ce:inverse.
    The same argument applies to the ordinal sums of the Fejér kernel. *)
Lemma aer_fit_integral_ordinal n (f : 'I_n -> R -> C) :
  (forall i, ct (f i)) ->
  ct (fun t => \sum_(i<n) f i t) /\
  J (fun t => \sum_(i<n) f i t) = \sum_(i<n) J (f i).
Proof.
elim: n f=> [|n ih] f cont.
- have same : (fun t => \sum_(i<0) f i t) = (fun _ : R => (0:C)).
    by apply: funext=> t; rewrite big_ord0.
  rewrite same big_ord0; split; first exact: aer_fit_continuous_constant.
  by rewrite (aer_fit_integral_constant aer_fit_period_order) mulr0.
pose g (i : 'I_n) := f (widen_ord (leqnSn n) i).
have [cg ig] := ih g (fun i => cont _).
have same : (fun t => \sum_(i<n.+1) f i t) =
    (fun t => (\sum_(i<n) g i t)+f ord_max t).
  by apply: funext=> t; rewrite big_ord_recr.
rewrite same big_ord_recr; split.
- exact (aer_fit_continuous_add cg (cont _)).
rewrite -ig.
exact (aer_fit_integral_add aer_fit_period_order cg (cont _)).
Qed.

(** Source for [aer_fit_orthogonality]: blueprint eq:ce:inverse.
    The primitive has equal endpoint values for each nonzero frequency. *)
Theorem aer_fit_orthogonality (k : int) :
  J (fun t => P (k%:~R*t)) = if k == 0 then emb len else 0.
Proof.
have ab := aer_fit_period_order.
case: (eqVneq k 0)=> [->|ne].
- have same : (fun t => P ((0:int)%:~R*t)) = (fun _ : R => (1:C)).
    by apply: funext=> t; rewrite mul0r aer_fit_phase_zero.
  by rewrite same (aer_fit_integral_constant ab) [pi+len]addrC addrK mulr1.
pose z := emb (k%:~R : R)*ii.
have nz : z != 0.
  apply/eqP=> eqn.
  have e := congr1 N eqn.
  rewrite /z complex_modulus_mul complex_modulus_real aer_fit_imaginary_modulus
    mulr1 (real_seminorm_zero (@complex_modulus_real_norm R).1) in e.
  by move/eqP: e; rewrite normr_eq0 intr_eq0 (negbTE ne).
have cf := @aer_fit_phase_continuous R (k%:~R : R).
have cz := aer_fit_continuous_product (@aer_fit_continuous_constant R z) cf.
have der (t : R) (_ : pi <= t <= up) :
    dc (fun s => P (k%:~R*s)) t (z*P (k%:~R*t)).
  rewrite /z -mulrA; exact (@aer_fit_phase_derivative R _ _).
have val := @aer_fit_integral_primitive R pi up ab _ _ pp cz der.
have last : (k%:~R:R)*up = k%:~R*pi+k%:~R*len by rewrite mulrDr.
rewrite (aer_fit_integral_scale ab z cf) last aer_fit_phase_add
  aer_fit_phase_period mulr1 subrr in val.
apply: (mulfI nz).
by rewrite mulr0.
Qed.
End FitOrthogonality.
