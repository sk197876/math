(** OpenAI (2026), Lemma 7.1. Real forms of the Fourier operators *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitConjugate FitLaplacian FitResolvent.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitStar.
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
Local Notation star := (@aer_fit_conjugate R m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation lap := (@aer_fit_laplacian R m).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation aug := (@aer_fit_augmented R m).
Local Notation inv := (@aer_fit_resolvent R m).


(** Source for [aer_fit_conjugate_negative]: blueprint eq:ce:inverse.
    Conjugation is real linear. *)
Lemma aer_fit_conjugate_negative (z : C) : conjugate (-z) = -conjugate z.
Proof.
have eqn := conjugate_add z (-z).
have zero : conjugate (0:C) = 0 by rewrite -[0](@rmorph0 _ _ emb) conjugate_real.
rewrite addrN zero in eqn.
by rewrite -(addKr (conjugate z) (conjugate (-z))) -eqn addr0.
Qed.


(** Source for [aer_fit_star_zero]: blueprint eq:ce:inverse.
    The zero sequence represents a real field. *)
Lemma aer_fit_star_zero : star zero = zero.
Proof.
by apply: funext=> k; rewrite /star -[0](@rmorph0 _ _ emb) conjugate_real.
Qed.

(** Source for [aer_fit_star_add]: blueprint eq:ce:inverse.
    The involution preserves sums. *)
Lemma aer_fit_star_add a b :
  star (fun k => a k+b k) = (fun k => star a k+star b k).
Proof. by apply: funext=> k; rewrite /star conjugate_add. Qed.

(** Source for [aer_fit_star_negative]: blueprint eq:ce:inverse.
    The involution preserves signs. *)
Lemma aer_fit_star_negative a :
  star (fun k => -a k) = (fun k => -star a k).
Proof. by apply: funext=> k; rewrite /star aer_fit_conjugate_negative. Qed.

(** Source for [aer_fit_star_subtract]: blueprint eq:ce:inverse.
    The involution preserves differences. *)
Lemma aer_fit_star_subtract a b :
  star (fun k => a k-b k) = (fun k => star a k-star b k).
Proof. by rewrite aer_fit_star_add aer_fit_star_negative. Qed.

(** Source for [aer_fit_star_sum]: blueprint eq:ce:inverse.
    Conjugate each entry of a finite sum. *)
Lemma aer_fit_star_sum (J : finType) (f : J -> coeff) :
  star (fun k => \sum_j f j k) = (fun k => \sum_j star (f j) k).
Proof.
apply: funext=> k; rewrite /star.
elim/big_ind2: _=> [|a b c y ac by0|i _] //.
- by rewrite -[0](@rmorph0 _ _ emb) conjugate_real.
by rewrite conjugate_add ac by0.
Qed.

(** Source for [aer_fit_star_derivative]: blueprint eq:ce:inverse.
    Both frequency reversal and complex conjugation change
    the sign of the first derivative multiplier. *)
Lemma aer_fit_star_derivative i a :
  star (d i a) = d i (star a).
Proof.
apply: funext=> k; rewrite /star /d ffunE intrN
  conjugate_mul conjugate_i_mul conjugate_real rmorphN mulrN opprK.
by [].
Qed.

(** Source for [aer_fit_star_laplacian]: blueprint eq:ce:inverse.
    The Laplacian preserves real fields. *)
Lemma aer_fit_star_laplacian a :
  star (lap a) = lap (star a).
Proof.
rewrite /lap (aer_fit_star_sum (fun i => d i (d i a))).
by apply: funext=> k; apply: eq_bigr=> i _; rewrite !aer_fit_star_derivative.
Qed.

(** Source for [aer_fit_star_resolvent]: blueprint eq:ce:inverse.
    For a real correcting bump, uniqueness of the augmented
    equation shows that its inverse is real. *)
Lemma aer_fit_star_resolvent b a :
  b 0 = 1 -> star b = b -> star (inv b a) = inv b (star a).
Proof.
move=> unit real.
have same f : star (aug b f) = aug b (star f).
  rewrite /aug aer_fit_star_add aer_fit_star_laplacian.
  apply: funext=> k; congr (_+_).
  have hit := congr1 (fun c => c k) real.
  by rewrite /star oppr0 conjugate_mul; rewrite /star in hit; rewrite hit.
apply: (@aer_fit_augmented_injective R m b unit).
by rewrite -same !(@aer_fit_resolvent_right R m b unit).
Qed.
End FitStar.
