(** OpenAI (2026), Lemma 7.1. A gain of one Fourier order from the gradient *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitSynthesis FitRecovery FitLattice
  FitPhase FitLaplacian.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitGradient.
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
Local Notation complete := (@complex_scalar_norm_complete R).
Local Notation sum := (@aer_fit_sum R _ CR N).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation E := (R_n R m).
Local Notation P := (@aer_fit_character R m).
Local Notation V := (@aer_fit_function R m).
Local Notation Q := ((m+2)%:Z).
Local Notation d := (@aer_fit_differentiate R m).


(** Source for [aer_fit_sup_coefficient]: blueprint eq:ce:inverse.
    Approximate uniformly by a polynomial containing the
    prescribed frequency. The discrete coefficient bound
    passes to the limit. *)
Lemma aer_fit_sup_coefficient t a A M :
  0 <= t -> W t a A ->
  (forall x, aer_fit_cube x -> N (V a x) <= M) ->
  forall k, N (a k) <= M.
Proof.
move=> tp ac sup k; rewrite leNgt; apply/negP=> lt.
have pos : 0 < (N (a k)-M)/2 by rewrite divr_gt0 // subr_gt0.
have finite := aer_fit_wiener_absolute tp ac.
have [D hit] := @aer_fit_synthesis_limit R _ E a P A
  (@aer_fit_character_modulus R m) finite _ pos.
pose B := k |` D.
have small x (inX : aer_fit_cube x) :
    N (\sum_(i <- B) a i*P i x) <= M+(N (a k)-M)/2.
  pose y := \sum_(i <- B) a i*P i x.
  have le : N (V a x-y) < (N (a k)-M)/2 := hit B (fsubsetU1 k D) x.
  rewrite (real_seminorm_subtract gn.1) in le.
  have tri := real_seminorm_triangle gn.1 (V a x) (y-V a x).
  rewrite addrC subrK in tri.
  exact (le_trans tri (lerD (sup x inX) (ltW le))).
have le := aer_fit_sample_coefficient (fset1U1 k D) small.
have larger y (my : M < y) : M+(y-M)/2 < y by lra.
have high := larger _ lt.
by rewrite (lt_geF high) in le.
Qed.

(** Source for [aer_fit_sup_weak]: blueprint ce:fit.
    A uniform bound on the open fundamental cube controls
    one fixed negative order. *)
Theorem aer_fit_sup_weak t a A M :
  0 <= t -> W t a A -> 0 <= M ->
  (forall x, aer_fit_cube x -> N (V a x) <= M) ->
  W (-Q) a ((2^+m*2)*M).
Proof.
move=> tp ac mp sup; rewrite -[(-Q)]subr0.
apply: aer_fit_lattice_bound=> // k.
rewrite /aer_fit_weight expr0z mulr1.
exact (aer_fit_sup_coefficient tp ac sup k).
Qed.

(** Source for [aer_fit_gradient_weight]: blueprint eq:ce:inverse.
    The frequency weight of order one is the sum of one
    and the absolute values of the coordinate frequencies. *)
Lemma aer_fit_gradient_weight t (a : coeff) k :
  w (t+1) k*N (a k) = w t k*N (a k)+\sum_(i<m) w t k*N (d i a k).
Proof.
have eqn : w 1 k = F k by rewrite /w expr1z.
rewrite aer_fit_weight_add eqn /F mulrDr mulr1 mulrDl.
congr (_+_); rewrite mulr_sumr mulr_suml.
apply: eq_bigr=> i _; rewrite /d !complex_modulus_mul complex_modulus_real
  aer_fit_imaginary_modulus mul1r.
by rewrite mulrA.
Qed.

(** Source for [aer_fit_gradient]: blueprint eq:ce:inverse.
    Sum the weight identity over arbitrary finite sets. *)
Theorem aer_fit_gradient t a A B :
  W t a A -> (forall i, W t (d i a) B) -> W (t+1) a (A+m%:R*B).
Proof.
move=> ac grad D.
under eq_bigr do rewrite aer_fit_gradient_weight.
rewrite big_split /= exchange_big.
apply: lerD (ac D) _.
have eqn0 (I : finType) : #|I|%:R*B = \sum_(j : I) B by rewrite sumr_const mulr_natl.
have eqn := eqn0 [the finType of 'I_m].
rewrite card_ord in eqn; rewrite eqn.
by apply: ler_sum=> i _; exact (grad i D).
Qed.
End FitGradient.
