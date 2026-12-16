(** OpenAI (2026), Lemma 7.1. The local right inverse in Fourier coordinates *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitSymbol FitWiener FitPhase.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitLaplacian.
Variables (R : realType) (m : nat).
Local Notation L := {ffun 'I_m -> int}.
Local Notation nu k i := (((k : L) i)%:~R : R).
Local Notation F := (@aer_fit_frequency R m).
Local Notation w := (@aer_fit_weight R m).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation CR := (restricted_space emb C^o).
Local Notation ii := (ComplexScalars.ii R).
Local Notation N := (@complex_modulus R).
Local Notation gn := (@complex_modulus_real_norm R).
Local Notation wp := (@aer_fit_weight_positive R m).
Local Notation coeff := (L -> C).
Local Notation W := (@aer_fit_wiener R m).
Local Notation E := (@aer_fit_symbol R m).
Local Notation law := (ComplexScalars.laws R).


(** Source for [aer_fit_differentiate]: blueprint eq:ce:inverse.
    The frequency in the i-th slot multiplies the coefficient. *)
Definition aer_fit_differentiate (i : 'I_m) (a : coeff) (k : L) :=
  ii*emb (nu k i)*a k.
Local Notation d := aer_fit_differentiate.

(** Source for [aer_fit_laplacian]: blueprint eq:ce:inverse.
    Sum the second derivatives. *)
Definition aer_fit_laplacian (a : coeff) (k : L) :=
  \sum_(i<m) d i (d i a) k.

(** Source for [aer_fit_poisson]: blueprint eq:ce:inverse.
    The constant mode is set to zero by the reciprocal at zero.
    The input will be corrected to have zero average. *)
Definition aer_fit_poisson (a : coeff) (k : L) :=
  emb (- (E k)^-1)*a k.

(** Source for [aer_fit_right_inverse]: blueprint eq:ce:inverse.
    The fixed bump outside the working patch is normalised by
    its mean. Subtract the constant mode times that bump. *)
Definition aer_fit_right_inverse (b a : coeff) :=
  aer_fit_poisson (fun k => a k-a 0*b k).

(** Source for [aer_fit_differentiation_bound]: blueprint
    eq:ce:inverse. Differentiation costs one order. *)
Lemma aer_fit_differentiation_bound t i a M :
  W (t+1) a M -> W t (d i a) M.
Proof.
move=> bd A; apply: le_trans _ (bd A); apply: ler_sum=> k _.
rewrite /d !complex_modulus_mul complex_modulus_real aer_fit_imaginary_modulus
  mul1r aer_fit_weight_add mulrA.
apply: (ler_wpM2r (complex_modulus_ge0 _)).
apply: (ler_wpM2l (ltW (wp _ _))).
exact (@aer_fit_frequency_coordinate R m k i).
Qed.

(** Source for [aer_fit_laplacian_multiplier]: blueprint
    eq:ce:inverse. The Laplacian multiplies the coefficient by
    the negative of the symbol. *)
Lemma aer_fit_laplacian_multiplier a k :
  aer_fit_laplacian a k = - (emb (E k)*a k).
Proof.
rewrite /aer_fit_laplacian /aer_fit_symbol rmorph_sum mulr_suml -sumrN.
apply: eq_bigr=> i _; rewrite /d mulrA.
by rewrite (mulrACA ii) (complex_i_square law) rmorphXn expr2 mulN1r mulNr.
Qed.

(** Source for [aer_fit_poisson_bound]: blueprint eq:ce:inverse.
    The inverse gains two orders. The mean is discarded. *)
Lemma aer_fit_poisson_bound t a M :
  W t a M -> W (t+2) (aer_fit_poisson a) ((1+m%:R)^+2*M).
Proof.
move=> bd; apply: (aer_fit_wiener_multiplier (sqr_ge0 _) bd)=> k.
rewrite /aer_fit_poisson complex_modulus_mul complex_modulus_real normrN.
case: (eqVneq k 0)=> [->|nz].
- have ez : E 0 = 0.
    apply: big1=> i _; rewrite ffunE.
    by change ((0:R)^+2 = 0); rewrite expr0n.
  rewrite ez invr0 normr0 mul0r mulr0.
  exact (mulr_ge0 (sqr_ge0 _) (mulr_ge0 (ltW (wp _ _)) (complex_modulus_ge0 _))).
have pos := le_trans ler01 (@aer_fit_symbol_gap R m k nz).
have inv : 0 <= (E k)^-1 by rewrite invr_ge0.
rewrite (ger0_norm inv) !mulrA.
exact (ler_wpM2r (complex_modulus_ge0 _) (@aer_fit_symbol_gain R m t k nz)).
Qed.

(** Source for [aer_fit_weight_constant]: blueprint eq:ce:inverse.
    The coefficient of the average has weight one at every order. *)
Lemma aer_fit_weight_constant t : w t 0 = 1.
Proof.
rewrite /aer_fit_weight /aer_fit_frequency big1 ?addr0 ?exp1rz //.
move=> i _; rewrite ffunE.
by change (`|(0:R)| = 0); rewrite normr0.
Qed.

(** Source for [aer_fit_right_inverse_bound]: blueprint
    eq:ce:inverse. Keep the finite-order norm of the bump in the
    estimate of the right inverse. *)
Theorem aer_fit_right_inverse_bound t b a M B :
  W t b B -> W t a M ->
  W (t+2) (aer_fit_right_inverse b a) ((1+m%:R)^+2*((1+B)*M)).
Proof.
move=> bb ba; apply: aer_fit_poisson_bound.
have mean := aer_fit_wiener_coefficient 0 ba.
rewrite aer_fit_weight_constant divr1 in mean.
have low := aer_fit_wiener_nonnegative bb.
apply: (aer_fit_wiener_order (le_refl _) _
  (aer_fit_wiener_subtract ba (aer_fit_wiener_scale (a 0) bb))).
by rewrite mulrDl mul1r lerD2l [B*M]mulrC; exact (ler_wpM2r low mean).
Qed.

(** Source for [aer_fit_right_inverse_equation]: blueprint
    eq:ce:inverse. The equation is exact up to the prescribed
    bump, with no error on its complement. *)
Theorem aer_fit_right_inverse_equation b a :
  b 0 = 1 -> forall k,
  aer_fit_laplacian (aer_fit_right_inverse b a) k = a k-a 0*b k.
Proof.
move=> unit k.
rewrite aer_fit_laplacian_multiplier /aer_fit_right_inverse /aer_fit_poisson.
case: (eqVneq k 0)=> [->|nz].
- by rewrite unit mulr1 subrr !mulr0 oppr0.
have ne := lt0r_neq0 (lt_le_trans ltr01 (@aer_fit_symbol_gap R m k nz)).
by rewrite mulrA -rmorphM mulrN (mulfV ne) rmorphN rmorph1 mulN1r opprK.
Qed.
End FitLaplacian.
