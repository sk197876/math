(** OpenAI (2026), Lemma 7.1. Restriction of the approximate density and reciprocal *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitConjugate FitLaplacian FitResolvent FitStar FitAlgebraLaws FitIteration FitSecondOrder FitEllipticMap FitRealPart FitAssociative FitCommuting FitAbsorb.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitPairLocalization.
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
Local Notation idx := (option 'I_m).
Local Notation part := (@aer_fit_partial R m).
Local Notation half := (emb (1/2)).

Local Notation Re := (@aer_fit_real_part R m).
Local Notation sub a b := (fun k => a k-b k).
Local Notation add a b := (fun k => a k+b k).
Variable t : int.

Variables (z u a e : coeff) (Z U A B : R).
Hypotheses (zc : W `|t| z Z) (uc : W t u U)
  (ac : W `|t| a A) (ec : W `|t| e B)
  (inverse : mul z (mul a e) = z).


(** Source for [aer_fit_pair_localization]: blueprint eq:ce:overlap.
    The local inverse and the density error pass to each
    smaller cutoff. The constant in the density estimate
    is multiplied by the norm of the new cutoff. *)
Theorem aer_fit_pair_localization r K X :
  W `|t| r K -> mul r z = r -> W t (mul z (sub u a)) X ->
  mul r (mul a e) = r /\ W t (mul r (sub u a)) (K*X).
Proof.
move=> rc rz first.
have pos := normr_ge0 t.
have z0 : W `| `|t| | z Z by rewrite (ger0_norm pos).
have r0 : W `| `|t| | r K by rewrite (ger0_norm pos).
split.
- have high := aer_fit_multiply_smooth pos ac ec.
  by rewrite -(aer_fit_absorb r0 z0 rz high) inverse.
have low := aer_fit_wiener_order (ler_norm _) (le_refl _) ac.
rewrite -(aer_fit_absorb rc zc rz (aer_fit_wiener_subtract uc low)).
exact (aer_fit_multiply_bound rc first).
Qed.
End FitPairLocalization.
