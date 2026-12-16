(** OpenAI (2026), Lemma 7.1. Summation of the columns of a Fourier operator *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitTransform.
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
Variables (t : int) (c : L -> R) (u : L -> coeff) (M : R).
Hypotheses (columns : forall k, W t (u k) (c k))
  (budget : forall B : {fset L}, (\sum_(k <- B) c k) <= M).

(** Source for [aer_fit_transform_rectangle]: blueprint
    eq:ce:inverse. Every finite rectangle obeys the bound
    obtained by summing the column bounds. *)
Lemma aer_fit_transform_rectangle (A B : {fset L}) :
  (\sum_(i <- A) \sum_(k <- B) w t i*N (u k i)) <= M.
Proof.
rewrite exchange_big; apply: le_trans _ (budget B).
by apply: ler_sum=> k _; exact (columns k A).
Qed.

(** Source for [aer_fit_transform]: blueprint eq:ce:inverse.
    Absolute summability of the column bounds gives a sum
    at the original order. *)
Theorem aer_fit_transform :
  exists b, W t b M /\ forall i, sum (fun k => u k i) (b i).
Proof.
have each i : exists z, sum (fun k => u k i) z.
  apply: (@aer_fit_absolute_sum_exists R _ CR N gn complete _ (M/w t i))=> B.
  have le := aer_fit_transform_rectangle [fset i] B.
  rewrite big_seq_fset1 in le.
  by rewrite ler_pdivlMr ?wp // mulrC mulr_sumr.
have [b total] := choice each.
exists b; split=> //.
exact (aer_fit_weighted_rows gn (wp t) total aer_fit_transform_rectangle).
Qed.

(** Source for [aer_fit_transform_value]: blueprint eq:ce:inverse.
    At nonnegative order the evaluation can be interchanged with
    the sum over columns. *)
Theorem aer_fit_transform_value :
  0 <= t -> exists b, W t b M /\ forall x, sum (fun k => V (u k) x) (V b x).
Proof.
move=> tp.
have [b [bc total]] := aer_fit_transform.
exists b; split=> // x.
pose f (p : L*L) := u p.1 p.2*P p.2 x.
have [z full] : exists z, sum f z.
  apply: (@aer_fit_absolute_sum_exists R _ CR N gn complete _ M).
  apply: (@aer_fit_rectangle_bound R _ _ _ _ _ _).
  - move=> p; exact: complex_modulus_ge0.
  move=> B D.
  apply: le_trans _ (budget B); apply: ler_sum=> k _.
  apply: le_trans _ (aer_fit_wiener_absolute tp (columns k) D).
  by apply: ler_sum=> i _; rewrite /f /= complex_modulus_mul aer_fit_character_modulus mulr1.
have row k : sum (fun i => f (k,i)) (V (u k) x) :=
  aer_fit_function_sum x tp (columns k).
have left := @aer_fit_sum_rows R _ CR N _ gn _ _ z full row.
pose h (p : L*L) := (p.2,p.1).
have inv : cancel h h by move=> [i j].
have changed := @aer_fit_sum_permutation R _ CR N _ h h _ _ inv inv full.
have part i : sum (fun k => f (h (i,k))) (b i*P i x) :=
  aer_fit_sum_right (P i x) (total i).
have right := @aer_fit_sum_rows R _ CR N _ gn _ _ z changed part.
by rewrite (aer_fit_sum_unique gn (aer_fit_function_sum x tp bc) right).
Qed.
End FitTransform.
