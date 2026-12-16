(** OpenAI (2026), Lemma 7.1. From the projected tensors to an elliptic error *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitAssociative FitLeibniz FitCommuting FitSecondOrder FitAbsorb FitLocality FitEqual FitBalance.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitMomentTensor.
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
Local Notation d := (@aer_fit_differentiate R m).
Local Notation idx := (option 'I_m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation add a b := (fun k => a k+b k).
Local Notation sub a b := (fun k => a k-b k).
Local Notation sq z := (mul z z).
Variable J : finType.
Local Notation field := (J -> coeff).
Local Notation flow := (J -> 'I_m -> coeff).
Local Notation drift := (J -> J -> 'I_m -> coeff).
Local Notation F0 := (@aer_fit_admits R m).
Local Notation E := (@aer_fit_equal R m).
Local Notation S := (@aer_fit_system R m J).
Local Notation M := (m%:R : R).
Local Notation Y := (#|J|%:R : R).

Local Notation tensor := (J -> 'I_m -> 'I_m -> coeff).
Local Notation plust a b := (fun r i j => add (a r i j) (b r i j)).
Local Notation plusf a b := (fun r i => add (a r i) (b r i)).


(** Source for [aer_fit_tensor_flux]: blueprint ce:fit.
    Contract the last index of the differentiated horizontal
    tensor. *)
Definition aer_fit_tensor_flux (H : tensor) : flow :=
  fun r i k => \sum_(j<m) d j (H r i j) k.
Local Notation div0 := aer_fit_tensor_flux.

(** Source for [aer_fit_tensor_add]: blueprint ce:fit.
    The divergence of a sum is the sum of the divergences. *)
Lemma aer_fit_tensor_add H D : div0 (plust H D) = plusf (div0 H) (div0 D).
Proof.
apply: funext=> r; apply: funext=> i; apply: funext=> k.
by rewrite /div0 -big_split /=; apply: eq_bigr=> j _; rewrite aer_fit_differentiate_add.
Qed.

Variable t : int.
Local Notation bd H A := (forall r i j, W (t+2) (H r i j) A).

(** Source for [aer_fit_moment_tensor_bound]: blueprint ce:fit.
    One derivative is spent in passing from the tensor
    to its divergence. *)
Lemma aer_fit_moment_tensor_bound H A :
  bd H A -> forall r i, W (t+1) (div0 H r i) (M*A).
Proof.
move=> hc r i.
have each j : W (t+1) (d j (H r i j)) A.
  apply: aer_fit_differentiation_bound; by rewrite -addrA; apply: hc.
have bound := @aer_fit_wiener_uniform_sum R m [the finType of 'I_m] (t+1)
  (fun j => d j (H r i j)) A each.
by rewrite card_ord in bound.
Qed.

Variables (Z : drift) (K : R).
Hypothesis smooth : forall r h i, W `|t| (Z r h i) K.
Local Notation P := (@aer_fit_balance R m J Z).
Local Notation cost A := (M*(M*A)+Y*(M*(K*(M*A)))).

(** Source for [aer_fit_tensor_error]: blueprint ce:fit.
    The stationary identities involve the true tensor [H].
    Replacing it by [F] costs the norm of the tensor error
    through two fewer orders. *)
Theorem aer_fit_tensor_error z (F H : tensor) (u : flow) (g : field) A B D :
  F0 (`|t|+1) z -> (forall r i, W (t+1) (u r i) A) ->
  bd (fun r i j => sub (F r i j) (H r i j)) B -> S t g D ->
  (forall r i, E (t+1) z (div0 H r i) (u r i)) ->
  (forall r, E t z (P u r) (g r)) ->
  exists h, S t h (D+cost B) /\ forall r, E t (sq z) (P (div0 F) r) (h r).
Proof.
move=> [C0 zc] uc err gc first second.
pose R0 : tensor := fun r i j => sub (F r i j) (H r i j).
have pay := aer_fit_moment_tensor_bound err.
have exact0 : F = plust H R0.
  apply: funext=> r; apply: funext=> i; apply: funext=> j; apply: funext=> k.
  by rewrite /R0 addrC subrK.
rewrite exact0 aer_fit_tensor_add.
apply: (@aer_fit_balance_error R m J Z t K smooth z _ u (div0 R0) g A (M*B) D
  (ex_intro _ _ zc) uc pay gc _ second).
move=> r i.
have hi : `|t+1| <= `|t|+1 by have := ler_normD t 1; rewrite normr1.
have z1 := aer_fit_wiener_order hi (le_refl _) zc.
apply: (aer_fit_equal_add (ex_intro _ _ z1) (first r i)).
exact (aer_fit_equal_refl _ (ex_intro _ _ (pay r i))).
Qed.
End FitMomentTensor.
