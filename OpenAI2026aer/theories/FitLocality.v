(** OpenAI (2026), Lemma 7.1. Locality of distributional derivatives *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitLeibniz FitSecondOrder FitCommuting FitProductRule FitRows FitAbsorb.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitLocality.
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
Local Notation D := (@aer_fit_partial R m).
Local Notation dc := (@aer_fit_on_cutoff R m).
Local Notation U := (@aer_fit_first_commutator R m).
Local Notation V := (@aer_fit_second_commutator R m).
Local Notation sq z := (mul z z).
Local Notation fourth z := (sq (sq z)).

(** Source for [aer_fit_partial_local]: blueprint eq:ce:inverse.
    If z annihilates a distribution then its square annihilates
    each derivative. Differentiate the product and multiply
    by z a second time. *)
Lemma aer_fit_partial_local t i z a Z A :
  W (`|t|+1) z Z -> W (t+1) a A ->
  mul z a = zero -> mul (sq z) (D i a) = zero.
Proof.
move=> zc ac off.
have low (s : int) : s <= s+1 by rewrite lerDl ler01.
have z0 := aer_fit_wiener_order (low _) (le_refl _) zc.
have a0 := aer_fit_wiener_order (low _) (le_refl _) ac.
have dz := aer_fit_on_cutoff_bound i zc.
have da := aer_fit_partial_bound i ac.
have one := aer_fit_multiply_bound dz a0.
have two := aer_fit_multiply_bound z0 da.
have identity := aer_fit_product_partial i zc ac.
rewrite off aer_fit_partial_zero in identity.
have eqn := congr1 (mul z) identity.
rewrite (@aer_fit_multiply_zero R m t z Z z0)
  (aer_fit_multiply_add z0 one two) (aer_fit_multiply_interchange z0 dz a0)
  off (@aer_fit_multiply_zero R m t _ _ dz) -(aer_fit_square z0 da) in eqn.
apply: funext=> k.
by have := congr1 (fun f => f k) eqn; rewrite add0r=> <-.
Qed.

(** Source for [aer_fit_pair_local]: blueprint eq:ce:inverse.
    Two such differentiations use the fourth power of the
    same multiplier. *)
Lemma aer_fit_pair_local t i j z a Z A :
  W (`|t|+2) z Z -> W (t+2) a A ->
  mul z a = zero -> mul (fourth z) (D i (D j a)) = zero.
Proof.
move=> zc ac off.
have zn : W (`|t|+1+1) z Z by rewrite -addrA.
have an : W (t+1+1) a A by rewrite -addrA.
have more : W (`|t+1|+1) z Z.
  apply: (aer_fit_wiener_order _ (le_refl _) zn).
  rewrite lerD2r; have := ler_normD t 1; by rewrite normr1.
have low : `|t|+1 <= `|t|+1+1 by rewrite lerDl ler01.
have z0 := aer_fit_wiener_order low (le_refl _) zn.
have pos : (0:int) <= `|t|+1 by rewrite addr_ge0 ?normr_ge0 ?ler01.
have sqb := aer_fit_multiply_smooth pos z0 z0.
exact (aer_fit_partial_local i sqb (aer_fit_partial_bound j an)
  (aer_fit_partial_local j more an off)).
Qed.

Variables (J : Type) (I : finType).
Local Notation S := (@aer_fit_system R m J).
Variables (source : J -> I -> J) (p q : J -> I -> idx) (c : J -> I -> coeff).
Local Notation P := (@aer_fit_second_order R m J I source p q c).
Local Notation cut := (@aer_fit_cut_system R m J).

(** Source for [aer_fit_system_local]: blueprint eq:ce:inverse.
    A matrix of multipliers preserves distributional locality
    after the differentiations have been taken. *)
Theorem aer_fit_system_local t z a Z A eps :
  W (`|t|+2) z Z -> S (t+2) a A ->
  (forall j r, W `|t| (c j r) eps) ->
  (forall j, mul z (a j) = zero) ->
  forall j, mul (fourth z) (P a j) = zero.
Proof.
move=> zc ac cc off.
pose f j r := D (p j r) (D (q j r) (a (source j r))).
have fc j r : W t (f j r) A := aer_fit_partial_pair _ _ (ac _).
have low : `|t| <= `|t|+2 by rewrite lerDl.
have z0 := aer_fit_wiener_order low (le_refl _) zc.
have square := aer_fit_multiply_smooth (normr_ge0 t) z0 z0.
have full := aer_fit_multiply_smooth (normr_ge0 t) square square.
have eqn := @aer_fit_rows_commute R m J I t c eps cc (fourth z) _ full f A fc.
move=> j; apply: funext=> k.
change (cut (fourth z) (aer_fit_rows c f) j k = 0).
rewrite eqn; apply: big1=> r _.
have vanish := aer_fit_pair_local (p j r) (q j r) zc (ac (source j r))
  (off (source j r)).
by rewrite /f vanish (@aer_fit_multiply_zero R m t _ _ (cc j r)).
Qed.
End FitLocality.
