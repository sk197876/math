(** OpenAI (2026), Lemma 7.1. Local identities of smooth multipliers *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitEvaluation
  FitRecovery FitConjugate.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitIdentity.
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
Local Notation cube := (@aer_fit_cube R m).
Local Notation star := (@aer_fit_conjugate R m).
Local Notation zero := (fun _ : L => (0:C)).

(** Source for [aer_fit_equal_coefficients]: blueprint eq:ce:inverse.
    Equality on the open period cube determines all coefficients.
    The values on the boundary of the cube are immaterial. *)
Lemma aer_fit_equal_coefficients t a b A B :
  0 <= t -> W t a A -> W t b B ->
  (forall x, cube x -> V a x = V b x) -> a = b.
Proof.
move=> tp ac bc eqn.
have ident x (cx : cube x) : V (fun k => a k-b k) x = 0.
  by rewrite (aer_fit_value_subtract x tp ac bc) (eqn x cx) subrr.
have each := aer_fit_recovery tp (aer_fit_wiener_subtract ac bc) ident.
by apply: funext=> k; apply/eqP; rewrite -subr_eq0; exact/eqP.
Qed.

(** Source for [aer_fit_support_identity]: blueprint eq:ce:inverse.
    A plateau containing the nonzero set of a multiplier
    supplies the coefficient identity used in the interior
    estimate. *)
Lemma aer_fit_support_identity t a b A B :
  0 <= t -> W t a A -> W t b B ->
  (forall x, cube x -> V a x != 0 -> V b x = 1) -> mul a b = a.
Proof.
move=> tp ac bc inside.
apply: (aer_fit_equal_coefficients tp (aer_fit_multiply_smooth tp ac bc) ac).
move=> x cx; rewrite (aer_fit_value_multiply x tp ac bc).
case: (eqVneq (V a x) 0)=> [->|nz]; first by rewrite mul0r.
by rewrite (inside x cx nz) mulr1.
Qed.

(** Source for [aer_fit_disjoint_identity]: blueprint eq:ce:inverse.
    A cut-off and a bump supported away from it have zero
    convolution of their Fourier coefficients. *)
Lemma aer_fit_disjoint_identity t a b A B :
  0 <= t -> W t a A -> W t b B ->
  (forall x, cube x -> V a x != 0 -> V b x = 0) -> mul a b = zero.
Proof.
move=> tp ac bc outside; apply: funext.
apply: (aer_fit_recovery tp (aer_fit_multiply_smooth tp ac bc)).
move=> x cx; rewrite (aer_fit_value_multiply x tp ac bc).
case: (eqVneq (V a x) 0)=> [->|nz]; first by rewrite mul0r.
by rewrite (outside x cx nz) mulr0.
Qed.

(** Source for [aer_fit_real_identity]: blueprint eq:ce:inverse.
    The involution on coefficients fixes precisely the series
    with real values on the period cube. *)
Lemma aer_fit_real_identity t a A :
  0 <= t -> W t a A ->
  (star a = a <-> forall x, cube x -> conjugate (V a x) = V a x).
Proof.
move=> tp ac; split=> [fixed x _|real].
- by rewrite -(aer_fit_conjugate_value x tp ac) fixed.
apply: (aer_fit_equal_coefficients tp (aer_fit_conjugate_bound ac) ac).
by move=> x cx; rewrite (aer_fit_conjugate_value x tp ac) (real x cx).
Qed.
End FitIdentity.
