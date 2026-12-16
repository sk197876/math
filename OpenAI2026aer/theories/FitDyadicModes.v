(** OpenAI (2026), Lemma 7.1. Doubling the test frequency between two dyadic scales *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitSynthesis FitCharacter FitLattice FitAction FitLaplacian FitPhase.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitDyadicModes.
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


(** Source for [aer_fit_double_mode]: blueprint eq:ce:overlap.
    The larger coordinate system sees twice the frequency
    when a test is given in the smaller coordinates. *)
Definition aer_fit_double_mode (k : L) := k+k.
Local Notation dbl := aer_fit_double_mode.

(** Source for [aer_fit_double_mode_injective]: blueprint eq:ce:overlap.
    The even frequencies form a subfamily of the original
    lattice. *)
Lemma aer_fit_double_mode_injective : injective dbl.
Proof.
move=> k h eqn; apply/ffunP=> i.
have same := congr1 (fun z : L => ((z i)%:~R : R)) eqn.
rewrite /dbl !ffunE !intrD in same.
apply/eqP; rewrite -subr_eq0 -(@intr_eq0 R) intrB subr_eq0.
apply/eqP; by lra.
Qed.

(** Source for [aer_fit_double_frequency]: blueprint eq:ce:overlap.
    Doubling a frequency increases its weight of order one
    by a factor at most two. *)
Lemma aer_fit_double_frequency k : F (dbl k) <= 2*F k.
Proof.
pose s (h : L) := \sum_(i<m) `|nu h i|.
have cap : s (dbl k) <= s k+s k.
  rewrite /s -big_split /=; apply: ler_sum=> i _.
  by rewrite /dbl ffunE intrD; exact: ler_normD.
change (1+s (dbl k) <= 2*(1+s k)).
by lra.
Qed.

(** Source for [aer_fit_double_weight]: blueprint eq:ce:overlap.
    The reciprocal power incurs the opposite loss. *)
Lemma aer_fit_double_weight d k :
  w (-d%:Z) k <= 2^+d*w (-d%:Z) (dbl k).
Proof.
have pos := @aer_fit_frequency_positive R m k.
have twice := @aer_fit_frequency_positive R m (dbl k).
have le := aer_fit_double_frequency k.
have power := lerXn2r d (ltW twice) (le_trans (ltW twice) le) le.
rewrite /w -!invr_expz ler_pdivlMr ?exprn_gt0 // mulrC ler_pdivrMr ?exprn_gt0 //.
by rewrite exprMn in power.
Qed.

(** Source for [aer_fit_even_series]: blueprint eq:ce:overlap.
    Pass to the even frequencies and allow a translation
    of the smaller chart. *)
Theorem aer_fit_even_series d a M z :
  W (-d%:Z) a M ->
  W (-d%:Z) (fun k => P (-k) z*a (dbl k)) (2^+d*M).
Proof.
move=> ac D.
have pos := exprn_ge0 d (ler0n R 2).
have bound := ler_wpM2l pos (ac (dbl @` D)).
rewrite mulr_sumr big_imfset in bound; last by move=> i j _ _; exact: aer_fit_double_mode_injective.
apply: le_trans _ bound.
apply: ler_sum=> k _.
rewrite complex_modulus_mul aer_fit_character_modulus mul1r mulrA.
exact (ler_wpM2r (complex_modulus_ge0 _) (aer_fit_double_weight d k)).
Qed.

(** Source for [aer_fit_shifted_series]: blueprint eq:ce:overlap.
    On a common scale a translation has no cost. *)
Lemma aer_fit_shifted_series t a M z :
  W t a M -> W t (fun k => P (-k) z*a k) M.
Proof.
move=> ac D.
under eq_bigr do rewrite complex_modulus_mul aer_fit_character_modulus mul1r.
exact (ac D).
Qed.
End FitDyadicModes.
