(** OpenAI (2026), Lemma 7.1. Nested cut-offs for weighted distributions *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitAlgebraLaws FitAssociative FitCommuting FitIteration FitRows.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitAbsorb.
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

Local Notation zero := (fun _ : L => (0:C)).
Local Notation sq z := (mul z z).
Variables (t : int) (z : coeff) (Z : R).
Hypothesis smooth : W `|t| z Z.

(** Source for [aer_fit_absorb]: blueprint eq:ce:inverse.
    If the outer cut-off equals one on the support of the
    inner one, the extra factor is immaterial. *)
Lemma aer_fit_absorb b a B A :
  W `|t| b B -> mul z b = z -> W t a A -> mul z (mul b a) = mul z a.
Proof.
move=> bc inside ac; apply: funext=> k.
by rewrite (aer_fit_multiply_associative smooth bc ac) inside.
Qed.

(** Source for [aer_fit_square]: blueprint eq:ce:inverse.
    A squared multiplier acts by two successive multiplications. *)
Lemma aer_fit_square a A :
  W t a A -> mul (sq z) a = mul z (mul z a).
Proof.
by move=> ac; apply: funext=> k; rewrite (aer_fit_multiply_associative smooth smooth ac).
Qed.

(** Source for [aer_fit_square_vanish]: blueprint eq:ce:inverse.
    Squaring a multiplier preserves its vanishing on a distribution. *)
Lemma aer_fit_square_vanish a A :
  W t a A -> mul z a = zero -> mul (sq z) a = zero.
Proof.
by move=> ac off; rewrite (aer_fit_square ac) off (@aer_fit_multiply_zero R m t z Z smooth).
Qed.

(** Source for [aer_fit_absorb_zero]: blueprint eq:ce:inverse.
    A local equation also holds after a further restriction. *)
Lemma aer_fit_absorb_zero b a B A :
  W `|t| b B -> mul z b = z -> W t a A -> mul b a = zero -> mul z a = zero.
Proof.
move=> bc inside ac off.
by rewrite -(aer_fit_absorb bc inside ac) off (@aer_fit_multiply_zero R m t z Z smooth).
Qed.

Variable J : Type.
Local Notation S := (@aer_fit_system R m J).
Local Notation cut := (@aer_fit_cut_system R m J).
Local Notation sub a b := (fun j k => a j k-b j k).

(** Source for [aer_fit_absorb_powers]: blueprint eq:ce:inverse.
    All powers used for interior regularity act as the identity
    after the final localisation. *)
Lemma aer_fit_absorb_powers n b a B A :
  W `|t| b B -> mul z b = z -> S t a A ->
  S t (iter n (cut b) a) (B^+n*A) /\
  cut z (iter n (cut b) a) = cut z a.
Proof.
move=> bc inside ac; elim: n=> [|n [bound eqn]].
- by rewrite expr0 mul1r.
rewrite iterS exprS -mulrA; split.
- exact (aer_fit_cut_system_bound bc bound).
rewrite -eqn; apply: funext=> j.
exact (aer_fit_absorb bc inside (bound j)).
Qed.

(** Source for [aer_fit_absorb_error]: blueprint eq:ce:inverse.
    The original weak error estimate passes to the regularised
    field on each smaller cut-off, independently of the number
    of regularity steps. *)
Theorem aer_fit_absorb_error n b a f B A D M :
  W `|t| b B -> mul z b = z -> S t a A -> S t f D ->
  S t (sub a f) M ->
  S t (cut z (sub a (iter n (cut b) f))) (Z*M).
Proof.
move=> bc inside ac fc error.
have [bound eqn] := aer_fit_absorb_powers n bc inside fc.
have same : cut z (sub a (iter n (cut b) f)) = cut z (sub a f).
  apply: funext=> j.
  have id := congr1 (fun u => u j) eqn.
  rewrite /cut (aer_fit_multiply_subtract smooth (ac j) (bound j))
    (aer_fit_multiply_subtract smooth (ac j) (fc j)).
  by rewrite /cut in id; rewrite id.
rewrite same; exact (aer_fit_cut_system_bound smooth error).
Qed.
End FitAbsorb.
