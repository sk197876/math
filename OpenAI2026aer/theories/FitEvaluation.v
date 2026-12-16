(** OpenAI (2026), Lemma 7.1. Evaluation of absolutely convergent products *)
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

Section FitEvaluation.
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

(** Source for [aer_fit_value_add]: blueprint eq:ce:inverse.
    Evaluate a sum term by term. *)
Lemma aer_fit_value_add t a b A B x :
  0 <= t -> W t a A -> W t b B ->
  V (fun k => a k+b k) x = V a x+V b x.
Proof.
move=> tp ac bc.
have one := aer_fit_function_sum x tp (aer_fit_wiener_add ac bc).
have two := aer_fit_sum_add gn (aer_fit_function_sum x tp ac)
  (aer_fit_function_sum x tp bc).
have same : (fun k => (a k+b k)*P k x) =
    (fun k => a k*P k x+b k*P k x) by apply: funext=> k; rewrite mulrDl.
rewrite same in one.
exact (aer_fit_sum_unique gn one two).
Qed.

(** Source for [aer_fit_value_subtract]: blueprint eq:ce:inverse.
    Evaluate the difference of two series. *)
Lemma aer_fit_value_subtract t a b A B x :
  0 <= t -> W t a A -> W t b B ->
  V (fun k => a k-b k) x = V a x-V b x.
Proof.
move=> tp ac bc.
have one := aer_fit_function_sum x tp (aer_fit_wiener_subtract ac bc).
have two := aer_fit_sum_subtract gn (aer_fit_function_sum x tp ac)
  (aer_fit_function_sum x tp bc).
have same : (fun k => (a k-b k)*P k x) =
    (fun k => a k*P k x-b k*P k x) by apply: funext=> k; rewrite mulrBl.
rewrite same in one.
exact (aer_fit_sum_unique gn one two).
Qed.

(** Source for [aer_fit_value_scale]: blueprint eq:ce:inverse.
    Evaluation is complex linear. *)
Lemma aer_fit_value_scale t z a A x :
  0 <= t -> W t a A ->
  V (fun k => z*a k) x = z*V a x.
Proof.
move=> tp ac.
have one := aer_fit_function_sum x tp (aer_fit_wiener_scale z ac).
have two := aer_fit_sum_left z (aer_fit_function_sum x tp ac).
have same : (fun k => z*a k*P k x) = (fun k => z*(a k*P k x))
  by apply: funext=> k; rewrite mulrA.
rewrite same in one.
exact (aer_fit_sum_unique gn one two).
Qed.

(** Source for [aer_fit_translate_bound]: blueprint eq:ce:inverse.
    Translating the argument preserves each weighted bound. *)
Lemma aer_fit_translate_bound t a A (y : E) :
  W t a A -> W t (fun k => a k*P k y) A.
Proof.
move=> ac B; apply: le_trans _ (ac B); apply: ler_sum=> k _.
by rewrite complex_modulus_mul aer_fit_character_modulus mulr1.
Qed.

(** Source for [aer_fit_value_translate]: blueprint eq:ce:inverse.
    Multiplication by a character translates the series. *)
Lemma aer_fit_value_translate t a A y x :
  0 <= t -> W t a A ->
  V (fun k => a k*P k y) x = V a (y+x).
Proof.
move=> tp ac.
have one := aer_fit_function_sum x tp (aer_fit_translate_bound y ac).
have two := aer_fit_function_sum (y+x) tp ac.
have same : (fun k => a k*P k y*P k x) = (fun k => a k*P k (y+x))
  by apply: funext=> k; rewrite aer_fit_character_translation mulrA.
rewrite same in one.
exact (aer_fit_sum_unique gn one two).
Qed.

(** Source for [aer_fit_value_multiply]: blueprint eq:ce:inverse.
    Sum the double series once by rows and once over pairs
    with prescribed total frequency. *)
Theorem aer_fit_value_multiply t a b A B x :
  0 <= t -> W t a A -> W t b B ->
  V (mul a b) x = V a x*V b x.
Proof.
move=> tp ac bc.
pose f (p : L*L) := a p.1*P p.1 x*(b p.2*P p.2 x).
have [z total] : exists z, sum f z.
  apply: (@aer_fit_absolute_sum_exists R _ CR N gn complete _ (A*B)).
  apply: (@aer_fit_rectangle_bound R _ _ _ _ _ _).
  - move=> p; exact: complex_modulus_ge0.
  move=> U D.
  have bp : 0 <= \sum_(j <- D) N (b j)
    by apply: sumr_ge0=> j _; exact: complex_modulus_ge0.
  have low := ler_wpM2r bp (aer_fit_wiener_absolute tp ac U).
  have high := ler_wpM2l (aer_fit_wiener_nonnegative ac) (aer_fit_wiener_absolute tp bc D).
  apply: le_trans _ (le_trans low high).
  rewrite mulr_suml; apply: ler_sum=> i _; rewrite mulr_sumr.
  apply: ler_sum=> j _; by rewrite /f /= !complex_modulus_mul
    !aer_fit_character_modulus !mulr1.
have row i : sum (fun j => f (i,j)) (a i*P i x*V b x) :=
  aer_fit_sum_left (a i*P i x) (aer_fit_function_sum x tp bc).
have left := @aer_fit_sum_rows R _ CR N _ gn _ _ z total row.
have left0 := aer_fit_sum_right (V b x) (aer_fit_function_sum x tp ac).
have eqn := aer_fit_sum_unique gn left left0.
pose h (p : L*L) := (p.2,p.1-p.2).
pose r (p : L*L) := (p.1+p.2,p.1).
have hr : cancel h r by move=> [i j]; rewrite /h /r /= addrC subrK.
have rh : cancel r h by move=> [i j]; rewrite /h /r /= [i+j]addrC addrK.
have changed := @aer_fit_sum_permutation R _ CR N _ h r _ z hr rh total.
have ac' : W `|t| a A by rewrite ger0_norm.
have part k : sum (fun i => f (h (k,i))) (mul a b k*P k x).
  have same : (fun i => f (h (k,i))) = (fun i => a i*b (k-i)*P k x).
    apply: funext=> i; rewrite /f /h /= mulrACA.
    by rewrite -aer_fit_character_frequency [i+(k-i)]addrC subrK.
  rewrite same; exact (aer_fit_sum_right (P k x) (aer_fit_multiply_sum k ac' bc)).
have right := @aer_fit_sum_rows R _ CR N _ gn _ _ z changed part.
have right0 := aer_fit_function_sum x tp (aer_fit_multiply_bound ac' bc).
exact (eq_trans (aer_fit_sum_unique gn right0 right) eqn).
Qed.
End FitEvaluation.
