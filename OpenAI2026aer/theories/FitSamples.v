(** OpenAI (2026), Lemma 7.1. Orthogonality on the finite circle *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From Federer Require Import RealTrigonometryUP CircularTrigonometryUP
  CircularTrigonometrySealed ComplexScalarCoordinateBounds.
From OpenAI2026aer Require Import FitPhase.
From OpenAI2026aer Require Import FitFejer.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitSamples.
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
Local Notation P := (@aer_fit_phase R).
Local Notation gn := (@complex_modulus_real_norm R).

Local Notation len := (pi+pi).
Local Notation pp := (real_trigonometry_pi_positive basic).

(** Source for [aer_fit_sample]: blueprint eq:ce:inverse.
    Use the midpoints of equal subintervals of the open period. *)
Definition aer_fit_sample n (i : 'I_n) :=
  -pi+(pi+i%:R*len)/n%:R.

(** Source for [aer_fit_sample_inside]: blueprint eq:ce:inverse.
    None of the sampling points is an endpoint. *)
Lemma aer_fit_sample_inside n (i : 'I_n) : `|aer_fit_sample i| < pi.
Proof.
have pos : 0 < (n%:R:R) by rewrite ltr0n; exact (leq_ltn_trans (leq0n _) (ltn_ord i)).
have low : 0 <= (i%:R:R) := ler0n _ _.
have hi : (i%:R:R)+1 <= n%:R.
  have le : (i.+1%:R:R) <= n%:R by rewrite ler_nat.
  by rewrite -addn1 natrD in le.
have lp := addr_gt0 pp pp.
have top := ler_wpM2r (ltW lp) hi.
have weak := mulr_ge0 low (ltW lp).
have strict := pp.
have above : 0 < (pi+i%:R*len)/n%:R by rewrite divr_gt0 //; lra.
have below : (pi+i%:R*len)/n%:R < len.
  rewrite ltr_pdivrMr // [len*n%:R]mulrC.
  by rewrite mulrDl mul1r in top; lra.
rewrite /aer_fit_sample ltr_norml; by apply/andP; split; lra.
Qed.

(** Source for [aer_fit_short_arc]: blueprint eq:ce:inverse.
    A nonzero phase angle of magnitude at most a half period
    does not represent the identity. *)
Lemma aer_fit_short_arc t : 0 < `|t| <= pi -> 1-P t != 0.
Proof.
move/andP=> [tp small].
have gap : 0 < 1-K `|t|.
  rewrite subr_gt0 -(real_cosine_zero basic).
  exact (circular_trig_cosine_decreases trig (le_refl _) (ltW pp)
    (ltW tp) small tp).
have pos := lt_le_trans gap (aer_fit_phase_separation (ltW tp) (le_refl _) small).
by rewrite -complex_modulus_eq0 gt_eqF.
Qed.

(** Source for [aer_fit_sample_mode]: blueprint eq:ce:inverse.
    The finite geometric sum annihilates each nonzero integer
    frequency with twice its magnitude at most the sample count. *)
Theorem aer_fit_sample_mode n (k : int) :
  (0 < n)%N -> 2* `|k%:~R:R| <= n%:R ->
  (\sum_(i<n) P (k%:~R*aer_fit_sample i)) =
    if k == 0 then n%:R else 0.
Proof.
move=> np cap.
case: (eqVneq k 0)=> [->|ne].
- under eq_bigr do rewrite mul0r aer_fit_phase_zero.
  by rewrite sumr_const card_ord.
pose t := k%:~R*len/n%:R.
have pos : 0 < (n%:R:R) by rewrite ltr0n.
have kp : 0 < `|k%:~R:R| by rewrite normr_gt0 intr_eq0.
have lp := addr_gt0 pp pp.
have arc : 0 < `|t| <= pi.
  rewrite /t normrM normfV normrM (ger0_norm (ltW lp)) (ger0_norm (ltW pos)).
  apply/andP; split; first by rewrite divr_gt0 ?mulr_gt0.
  rewrite ler_pdivrMr //.
  have twice : `|k%:~R:R|*len = pi*(2* `|k%:~R:R|) by ring.
  rewrite twice; exact (ler_wpM2l (ltW pp) cap).
have turn : n%:R*t = k%:~R*len.
  by rewrite /t mulrC divfK ?lt0r_neq0.
have vanish : aer_fit_modes n t = 0.
  apply: (mulfI (aer_fit_short_arc arc)).
  by rewrite aer_fit_modes_geometric turn aer_fit_phase_period subrr mulr0.
pose a := k%:~R*(-pi+pi/n%:R).
have same (i : 'I_n) : k%:~R*aer_fit_sample i = a+i%:R*t :> R.
  by rewrite /aer_fit_sample /a /t; ring.
transitivity (P a*aer_fit_modes n t); last by rewrite vanish mulr0.
rewrite /aer_fit_modes mulr_sumr; apply: eq_bigr=> i _.
by rewrite same aer_fit_phase_add.
Qed.
End FitSamples.
