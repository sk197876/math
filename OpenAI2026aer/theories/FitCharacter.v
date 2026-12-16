(** OpenAI (2026), Lemma 7.1. The periodic realisation of the coefficients *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitCircleWeight FitGrid.
From Federer Require Import GrassmannAbbreviations RealTrigonometryUP
  CircularTrigonometryUP CircularTrigonometrySealed.
From OpenAI2026aer Require Import FitPhase FitSumExistence FitSum FitSynthesis
  FitTensor FitProductLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitCharacter.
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

Local Notation G := (@aer_fit_grid m).
Local Notation W := (@aer_fit_wiener R m).
Local Notation W1 := (@aer_fit_circle_weight R).
Local Notation E := (R_n R m).
Local Notation P := (@aer_fit_phase R).
Local Notation complete := (@complex_scalar_norm_complete R).
Local Notation abs := (@aer_fit_absolute R _ CR N).
Local Notation sum := (@aer_fit_sum R _ CR N).
Local Notation mode := (fun (k : int) (x : R) => P (k%:~R*x)).
Local Notation circle a := (@aer_fit_synthesis R _ R a mode).

(** Source for [aer_fit_cube]: blueprint eq:ce:inverse.
    The open cube of side length two half periods is a
    fundamental region for the series. *)
Definition aer_fit_cube (x : E) := forall i, `|x i| < @CircularTrigonometry.half_period R.

(** Source for [aer_fit_character]: blueprint eq:ce:inverse.
    Evaluate the character of the integer lattice at an ordinary
    point of the parameter space. *)
Definition aer_fit_character (k : L) (x : E) :=
  P (\sum_(i<m) nu k i*x i).
Local Notation phase := aer_fit_character.

(** Source for [aer_fit_character_modulus]: blueprint eq:ce:inverse.
    Every character has constant modulus one. *)
Lemma aer_fit_character_modulus k x : N (phase k x) = 1.
Proof. exact: aer_fit_phase_modulus. Qed.

(** Source for [aer_fit_character_factor]: blueprint eq:ce:inverse.
    The characters are products of the scalar exponentials. *)
Lemma aer_fit_character_factor k x :
  phase k x = \prod_(i<m) mode (k i) (x i).
Proof.
rewrite /phase; elim/big_ind2: _=> [|a b z w h g|i _] //.
- exact: aer_fit_phase_zero.
by rewrite aer_fit_phase_add h g.
Qed.

(** Source for [aer_fit_character_frequency]: blueprint eq:ce:inverse.
    Multiplication adds the frequencies. *)
Lemma aer_fit_character_frequency k h x :
  phase (k+h) x = phase k x*phase h x.
Proof.
rewrite !aer_fit_character_factor -big_split /=.
by apply: eq_bigr=> i _; rewrite ffunE intrD mulrDl aer_fit_phase_add.
Qed.

(** Source for [aer_fit_character_translation]: blueprint eq:ce:inverse.
    Translation multiplies by a character value. *)
Lemma aer_fit_character_translation k x y :
  phase k (x+y) = phase k x*phase k y.
Proof.
rewrite !aer_fit_character_factor -big_split /=.
by apply: eq_bigr=> i _; rewrite ffunE mulrDr aer_fit_phase_add.
Qed.

(** Source for [aer_fit_wiener_absolute]: blueprint eq:ce:inverse.
    Nonnegative orders give absolutely summable coefficients. *)
Lemma aer_fit_wiener_absolute t a M : 0 <= t -> W t a M -> abs a M.
Proof.
move=> tp bd A; have low := @aer_fit_wiener_order R m t 0 a M M tp (le_refl _) bd A.
move: low; under eq_bigr do rewrite /w expr0z mul1r.
by [].
Qed.

(** Source for [aer_fit_function]: blueprint eq:ce:inverse.
    Evaluate the Fourier series in physical coordinates. *)
Definition aer_fit_function (a : coeff) :=
  @aer_fit_synthesis R _ E a phase.
Local Notation value := aer_fit_function.

(** Source for [aer_fit_function_sum]: blueprint eq:ce:inverse.
    The unrestricted sum converges at every point. *)
Lemma aer_fit_function_sum t a M x :
  0 <= t -> W t a M ->
  sum (fun k => a k*phase k x) (value a x).
Proof.
move=> tp bd.
have finite := aer_fit_wiener_absolute tp bd.
exact (@aer_fit_series_converges R _ CR N gn complete _ M
  (@aer_fit_synthesis_absolute R _ E a phase M
    aer_fit_character_modulus finite x)).
Qed.

(** Source for [aer_fit_function_bound]: blueprint eq:ce:inverse.
    The bound on the coefficients gives a uniform bound on the function. *)
Lemma aer_fit_function_bound t a M x :
  0 <= t -> W t a M -> N (value a x) <= M.
Proof.
move=> tp bd.
exact (@aer_fit_synthesis_bound R _ E a phase M
  aer_fit_character_modulus (aer_fit_wiener_absolute tp bd) x).
Qed.

(** Source for [aer_fit_function_product]: blueprint eq:ce:inverse.
    The Fourier series of a tensor gives the product of the
    one-dimensional Fourier series. *)
Theorem aer_fit_function_product (a : 'I_m -> int -> C) d M x :
  (forall i, W1 d (a i) M) ->
  value (aer_fit_tensor a) x = \prod_(i<m) circle (a i) (x i).
Proof.
move=> bd.
have high := @aer_fit_tensor_bound R m a d M bd.
have pos : 0 <= d%:Z by [].
have full := aer_fit_function_sum x pos high.
pose u (i : 'I_m) (n : int) := a i n*mode n (x i).
have same : (fun k => aer_fit_tensor a k*phase k x) =
    (fun k : L => \prod_(i<m) u i (k i)).
  by apply: funext=> k; rewrite /u big_split /= -aer_fit_character_factor.
rewrite same in full.
apply: (@aer_fit_grid_factor_limit R m u (fun i => circle (a i) (x i)) _ _ full)=> i.
have cap := aer_fit_circle_absolute (bd i).
have unit (n : int) (t : R) : N (mode n t) = 1 := aer_fit_phase_modulus _.
exact (@aer_fit_series_converges R _ CR N gn complete _ M
  (@aer_fit_synthesis_absolute R _ R (a i) mode M unit cap (x i))).
Qed.
End FitCharacter.
