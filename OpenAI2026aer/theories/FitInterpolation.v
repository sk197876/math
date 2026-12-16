(** OpenAI (2026), Lemma 7.1. Interpolation between the weak and strong orders *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitInterpolation.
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

(** Source for [aer_fit_interpolation_weight]: blueprint ce:fit.
    Split the frequencies at a real threshold. For the upper
    range use one spare order. *)
Lemma aer_fit_interpolation_weight (s t : int) K k :
  s <= t -> 0 < K -> w t k <= K ^ (t-s)*w s k+K^-1*w (t+1) k.
Proof.
move=> st kp.
have fp := ltW (@aer_fit_frequency_positive R m k).
have up : 0 <= t-s by rewrite subr_ge0.
have power := exprz_gt0 (t-s) kp.
case: (lerP (F k) K)=> test.
- have ip : 0 <= K^-1 by rewrite invr_ge0 ltW.
  apply: (ler_wpDr (mulr_ge0 ip (ltW (wp _ _)))).
  have le : w (t-s) k <= K ^ (t-s) := ler_wpXz2r up fp (ltW kp) test.
  by have := ler_wpM2r (ltW (wp s k)) le; rewrite -aer_fit_weight_add subrK.
apply: (ler_wpDl (mulr_ge0 (ltW power) (ltW (wp _ _)))).
rewrite mulrC ler_pdivlMr // aer_fit_weight_add.
rewrite /w expr1z; exact (ler_wpM2l (ltW (wp t k)) (ltW test)).
Qed.

(** Source for [aer_fit_interpolate]: blueprint ce:fit.
    Interpolating loses no dimension factor because both
    estimates use the same summability exponent. *)
Lemma aer_fit_interpolate s t K a A B :
  s <= t -> 0 < K -> W s a A -> W (t+1) a B ->
  W t a (K ^ (t-s)*A+K^-1*B).
Proof.
move=> st kp low high D.
have one := ler_wpM2l (ltW (exprz_gt0 (t-s) kp)) (low D).
have ip : 0 <= K^-1 by rewrite invr_ge0 ltW.
have two := ler_wpM2l ip (high D).
apply: le_trans _ (lerD one two).
rewrite !mulr_sumr -big_split /=.
apply: ler_sum=> k _.
rewrite !mulrA -mulrDl.
exact (ler_wpM2r (complex_modulus_ge0 _) (aer_fit_interpolation_weight k st kp)).
Qed.

(** Source for [aer_fit_interpolation_small]: blueprint ce:fit.
    The threshold on the weak norm is uniform for a bounded
    family in the stronger norm. *)
Theorem aer_fit_interpolation_small s t B e :
  s <= t -> 0 <= B -> 0 < e ->
  exists d, 0 < d /\ forall a, W s a d -> W (t+1) a B -> W t a e.
Proof.
move=> st bp ep.
have half : 0 < e/2 by rewrite divr_gt0.
pose K := (B+1)/(e/2).
have bp1 : 0 < B+1 by lra.
have kp : 0 < K by rewrite /K divr_gt0.
have pos := exprz_gt0 (t-s) kp.
pose d := (e/2)/(K ^ (t-s)).
exists d; split; first by rewrite /d divr_gt0.
move=> a low high.
have first : K ^ (t-s)*d = e/2 by rewrite /d mulrC divfK // lt0r_neq0.
have second : K^-1*B <= e/2.
  rewrite mulrC ler_pdivrMr // /K [(e/2)*_]mulrC divfK ?lt0r_neq0 //.
  by rewrite lerDl ler01.
apply: (aer_fit_wiener_order (le_refl _) _ (aer_fit_interpolate st kp low high)).
by rewrite first; have := lerD (le_refl (e/2)) second; rewrite -splitr.
Qed.
End FitInterpolation.
