(** OpenAI (2026), Lemma 7.1. Local Fourier expansions of contracted characters *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase FitResolvent FitBox FitMonomial.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitDilation.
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
Local Notation wave := (@aer_fit_wave R m).
Local Notation cube := (@aer_fit_cube R m).
Variable s : R.
Hypothesis shrink : `|s| <= 1.

(** Source for [aer_fit_integer_part]: blueprint eq:ce:inverse.
    Keep the integer part of each contracted frequency. *)
Definition aer_fit_integer_part (k : L) : L :=
  [ffun i => Num.floor (s*nu k i)].
Local Notation h := aer_fit_integer_part.

(** Source for [aer_fit_fractional_part]: blueprint eq:ce:inverse.
    The residual frequency lies in the unit cube. *)
Definition aer_fit_fractional_part (k : L) : E :=
  [ffun i => s*nu k i-nu (h k) i].
Local Notation u := aer_fit_fractional_part.

(** Source for [aer_fit_fractional_bound]: blueprint eq:ce:inverse.
    The residual estimate is uniform in the original frequency. *)
Lemma aer_fit_fractional_bound k i : `|u k i| <= 1.
Proof.
rewrite /u /h !ffunE -RfloorE ger0_norm ?subr_ge0 ?Rfloor_le //.
have le := lt_succ_Rfloor (s*nu k i); by lra.
Qed.

(** Source for [aer_fit_integer_bound]: blueprint eq:ce:inverse.
    Each coordinate of the integer part has magnitude at most
    that of the corresponding original coordinate. *)
Lemma aer_fit_integer_bound k i : `|nu (h k) i| <= `|nu k i|.
Proof.
have small : `|s*nu k i| <= `|nu k i| by rewrite normrM; exact (ler_piMl (normr_ge0 _) shrink).
rewrite /h ffunE -RfloorE ler_norml; apply/andP; split.
- rewrite -intr_norm -intrN -Rfloor_ge_int intrN intr_norm.
  by move: small; rewrite ler_norml=> /andP[].
exact (le_trans (Rfloor_le _) (le_trans (ler_norm _) small)).
Qed.

(** Source for [aer_fit_integer_weight]: blueprint eq:ce:inverse.
    A contraction does not increase the positive order weight
    of the integer part. *)
Lemma aer_fit_integer_weight (d : nat) k :
  w d%:Z (h k) <= w d%:Z k.
Proof.
rewrite /w; apply: (lerXn2r d (ltW (@aer_fit_frequency_positive R m _))
  (ltW (@aer_fit_frequency_positive R m _))).
rewrite /F lerD2l; by apply: ler_sum=> i _; exact: aer_fit_integer_bound.
Qed.

(** Source for [aer_fit_dilation_character]: blueprint eq:ce:inverse.
    Separate the integer part before localising the remaining wave. *)
Lemma aer_fit_dilation_character k x :
  P k (s *: x) = wave (u k) x*P (h k) x.
Proof.
rewrite /P /wave -aer_fit_phase_add -big_split /=.
congr (aer_fit_phase _); apply: eq_bigr=> i _.
have ex : s *: x i = s * x i by [].
rewrite /u !ffunE ex.
by ring.
Qed.

(** Source for [aer_fit_dilation_column]: blueprint eq:ce:inverse.
    A single cut-off works at all frequencies, with the original
    weight as an upper bound up to the fixed multiplier cost. *)
Theorem aer_fit_dilation_column (d : nat) (v : E -> C) M :
  0 <= M ->
  (forall z : E, (forall i, `|z i| <= 1) -> exists a,
      W d%:Z a M /\ forall x, cube x -> V a x = v x*wave z x) ->
  forall k, exists b, W d%:Z b (w d%:Z k*M) /\
    forall x, cube x -> V b x = v x*P k (s *: x).
Proof.
move=> mp cut k.
have [a [ac eqn]] := cut (u k) (aer_fit_fractional_bound k).
have pos : (0:int) <= d%:Z by [].
exists (aer_fit_modulate (h k) a); split.
- apply: (aer_fit_wiener_order (le_refl _) _ (aer_fit_modulate_bound (h k) ac)).
  rewrite (ger0_norm pos); exact (ler_wpM2r mp (aer_fit_integer_weight d k)).
by move=> x hx; rewrite (aer_fit_modulate_value _ _ pos ac) (eqn x hx)
  aer_fit_dilation_character mulrA.
Qed.
End FitDilation.
