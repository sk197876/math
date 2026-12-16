(** OpenAI (2026), Lemma 7.1. The finite trigonometric kernel *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From Federer Require Import RealTrigonometryUP CircularTrigonometryUP
  CircularTrigonometrySealed ComplexScalarCoordinateBounds.
From OpenAI2026aer Require Import FitPhase.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitFejer.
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


(** Source for [aer_fit_modes]: blueprint eq:ce:inverse.
    Add the first n nonnegative modes. *)
Definition aer_fit_modes n (x : R) := \sum_(j<n) P (j%:R*x).
Local Notation Z := aer_fit_modes.

(** Source for [aer_fit_fejer]: blueprint eq:ce:inverse.
    Use the Fejér kernel multiplied by n. *)
Definition aer_fit_fejer n x := N (Z n x)^+2.
Local Notation F := aer_fit_fejer.

(** Source for [aer_fit_modes_geometric]: blueprint eq:ce:inverse.
    Multiply the finite geometric sum by one minus its ratio. *)
Lemma aer_fit_modes_geometric n x :
  (1-P x)*Z n x = 1-P (n%:R*x).
Proof.
elim: n=> [|n ih].
- by rewrite /Z big_ord0 mulr0 mul0r aer_fit_phase_zero subrr.
rewrite /Z big_ord_recr /= mulrDr.
rewrite /Z in ih.
have succ : P (n.+1%:R*x) = P x*P (n%:R*x)
  by rewrite -[n.+1]add1n natrD mulrDl mul1r aer_fit_phase_add.
rewrite ih succ.
by ring.
Qed.

(** Source for [aer_fit_fejer_modes]: blueprint eq:ce:inverse.
    The kernel is a finite sum of differences of frequencies. *)
Lemma aer_fit_fejer_modes n x :
  emb (F n x) = \sum_(i<n) \sum_(j<n) P ((i%:R-j%:R)*x).
Proof.
have eqn : conjugate (Z n x) = \sum_(j<n) conjugate (P (j%:R*x)).
  rewrite /Z; elim/big_ind2: _=> [|a b d e h g|j _] //.
  - by rewrite /conjugate re_zero im_zero rmorph0 mulr0 subrr.
  by rewrite conjugate_add h g.
rewrite /F complex_modulus_sqr -mul_conjugate eqn /Z mulr_suml.
apply: eq_bigr=> i _; rewrite mulr_sumr; apply: eq_bigr=> j _.
by rewrite mulrBl aer_fit_phase_add aer_fit_phase_opposite.
Qed.

(** Source for [aer_fit_phase_gap]: blueprint eq:ce:inverse.
    Reflect the second half of a period into the first.
    This gives the same gap from one on each half. *)
Lemma aer_fit_phase_gap x d :
  0 <= d -> d <= `|x| -> `|x| <= pi+pi-d -> 1-K d <= N (1-P x).
Proof.
move=> dp low high.
case: (lerP `|x| pi)=> mid; first exact (aer_fit_phase_separation dp low mid).
have rev : d <= pi+pi- `|x| by lra.
have top : pi+pi- `|x| <= pi by lra.
have even : K `|x| = K x.
  case: (lerP 0 x)=> s; first by rewrite ger0_norm.
  by rewrite ler0_norm ?ltW // (circular_trig_cosine_even trig).
have same : K (pi+pi- `|x|) = K x.
  rewrite addrC addrA !(real_cosine_half_period basic) opprK.
  by rewrite (circular_trig_cosine_even trig) even.
have le : K (pi+pi- `|x|) <= K d.
  case: (eqVneq d (pi+pi- `|x|))=> [->|ne]; first exact: le_refl.
  have lt : d < pi+pi- `|x| by rewrite lt_neqAle ne rev.
  exact (ltW (circular_trig_cosine_decreases trig dp (le_trans rev top)
    (le_trans dp rev) top lt)).
rewrite same in le.
have real0 := complex_modulus_real_part_bound (1-P x).
rewrite (complex_re_add law) (complex_re_one law) re_neg /P aer_fit_complex_real in real0.
exact (le_trans (lerB (le_refl _) le) (le_trans (ler_norm _) real0)).
Qed.

(** Source for [aer_fit_fejer_away]: blueprint eq:ce:inverse.
    A fixed distance from the endpoints of the period bounds
    the kernel independently of the number of frequencies. *)
Lemma aer_fit_fejer_away n x d :
  0 < d -> d <= `|x| -> `|x| <= pi+pi-d ->
  F n x <= (2/(1-K d))^+2.
Proof.
move=> dp low high.
have upper : d <= pi by lra.
have gap : 0 < 1-K d.
  rewrite subr_gt0 -(real_cosine_zero basic).
  exact (circular_trig_cosine_decreases trig (le_refl _) (le_trans (ltW dp) upper)
    (ltW dp) upper dp).
have one : N 1 = 1.
  by rewrite -[1](@rmorph1 _ _ emb) complex_modulus_real normr1.
have bd : N (Z n x) <= 2/(1-K d).
  rewrite ler_pdivlMr // mulrC.
  apply: le_trans (ler_wpM2r (complex_modulus_ge0 _)
    (aer_fit_phase_gap (ltW dp) low high)) _.
  rewrite -complex_modulus_mul aer_fit_modes_geometric.
  apply: le_trans (real_seminorm_triangle gn.1 _ _) _.
  by rewrite one (real_seminorm_negate gn.1) aer_fit_phase_modulus.
exact (lerXn2r 2 (complex_modulus_ge0 _) (le_trans (complex_modulus_ge0 _) bd) bd).
Qed.
End FitFejer.
