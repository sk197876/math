(** OpenAI (2026), Lemma 7.1. Complex conjugation on the frequency lattice *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitConjugate.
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

(** Source for [aer_fit_conjugate_modulus]: blueprint eq:ce:inverse.
    Conjugation preserves the scalar norm. *)
Lemma aer_fit_conjugate_modulus (z : C) : N (conjugate z) = N z.
Proof.
have eqn : N (conjugate z)^+2 = N z^+2.
  by rewrite !complex_modulus_sqr /norm_square re_conjugate im_conjugate sqrrN.
have p := complex_modulus_ge0 z.
have q := complex_modulus_ge0 (conjugate z).
by apply/eqP; rewrite eq_le -(ler_sqr q p) -(ler_sqr p q) eqn !lexx.
Qed.

(** Source for [aer_fit_sum_conjugate]: blueprint eq:ce:inverse.
    Conjugate an absolutely convergent family term by term. *)
Lemma aer_fit_sum_conjugate (I : choiceType) (f : I -> C) z :
  sum f z -> sum (fun i => conjugate (f i)) (conjugate z).
Proof.
have zero : conjugate (0:C) = 0 by rewrite -[0](@rmorph0 _ _ emb) conjugate_real.
apply: (@aer_fit_sum_map R I CR N gn CR N (@conjugate R) 1 f z
  ler01 zero (@conjugate_add R)).
by move=> y; rewrite aer_fit_conjugate_modulus mul1r.
Qed.

(** Source for [aer_fit_conjugate]: blueprint eq:ce:inverse.
    Reverse the frequencies before conjugating the coefficients. *)
Definition aer_fit_conjugate (a : coeff) (k : L) := conjugate (a (-k)).
Local Notation star := aer_fit_conjugate.

(** Source for [aer_fit_conjugate_twice]: blueprint eq:ce:inverse.
    The operation is an involution. *)
Lemma aer_fit_conjugate_twice a : star (star a) = a.
Proof. by apply: funext=> k; rewrite /star opprK conjugateK. Qed.

(** Source for [aer_fit_conjugate_bound]: blueprint eq:ce:inverse.
    The weight is even at every order. *)
Lemma aer_fit_conjugate_bound t a A : W t a A -> W t (star a) A.
Proof.
move=> ac B; have cap := ac ((fun k => -k) @` B).
rewrite big_imfset in cap; last by move=> i j _ _; exact: oppr_inj.
apply: le_trans _ cap; apply: ler_sum=> k _ /=.
by rewrite /star aer_fit_conjugate_modulus /w aer_fit_frequency_even.
Qed.

(** Source for [aer_fit_conjugate_character]: blueprint eq:ce:inverse.
    Conjugation of a character changes the sign of its frequency. *)
Lemma aer_fit_conjugate_character k x : P (-k) x = conjugate (P k x).
Proof.
rewrite /P -aer_fit_phase_opposite -sumrN.
by congr (aer_fit_phase _); apply: eq_bigr=> i _; rewrite ffunE intrN mulNr.
Qed.

(** Source for [aer_fit_conjugate_value]: blueprint eq:ce:inverse.
    Evaluation intertwines the two conjugations. *)
Theorem aer_fit_conjugate_value t a A x :
  0 <= t -> W t a A -> V (star a) x = conjugate (V a x).
Proof.
move=> tp ac.
have total := aer_fit_function_sum x tp ac.
pose h (k : L) := -k.
have inv : cancel h h := opprK.
have one := aer_fit_sum_conjugate
  (@aer_fit_sum_permutation R _ CR N _ h h _ _ inv inv total).
have two := aer_fit_function_sum x tp (aer_fit_conjugate_bound ac).
have same : (fun k => conjugate (a (h k)*P (h k) x)) =
    (fun k => star a k*P k x).
  by apply: funext=> k; rewrite /h conjugate_mul aer_fit_conjugate_character conjugateK.
rewrite same in one.
exact (aer_fit_sum_unique gn two one).
Qed.

(** Source for [aer_fit_conjugate_product]: blueprint eq:ce:inverse.
    Conjugation respects products with distributions. *)
Theorem aer_fit_conjugate_product t a b A B :
  W `|t| a A -> W t b B -> star (mul a b) = mul (star a) (star b).
Proof.
move=> ac bc; apply: funext=> k.
pose h (j : L) := -j.
have inv : cancel h h := opprK.
have one := aer_fit_sum_conjugate
  (@aer_fit_sum_permutation R _ CR N _ h h _ _ inv inv
    (aer_fit_multiply_sum (-k) ac bc)).
have two := aer_fit_multiply_sum k (aer_fit_conjugate_bound ac)
  (aer_fit_conjugate_bound bc).
have same : (fun j => conjugate (a (h j)*b (-k-h j))) =
    (fun j => star a j*star b (k-j)).
  by apply: funext=> j; rewrite /star /h conjugate_mul opprD.
rewrite same in one.
exact (aer_fit_sum_unique gn one two).
Qed.
End FitConjugate.
