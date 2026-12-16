(** OpenAI (2026), Lemma 7.1. Terms arising when a derivative falls on the cut-off *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitLeibniz FitSecondOrder FitCommuting.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitProductRule.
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

(** Source for [aer_fit_on_cutoff]: blueprint eq:ce:inverse.
    If no derivative is prescribed, there is no contribution
    from differentiation of the cut-off. *)
Definition aer_fit_on_cutoff (i : idx) (c : coeff) :=
  if i is Some j then d j c else zero.
Local Notation dc := aer_fit_on_cutoff.

(** Source for [aer_fit_on_cutoff_bound]: blueprint eq:ce:inverse.
    Each derivative of the multiplier costs at most one order. *)
Lemma aer_fit_on_cutoff_bound t i c K :
  W (t+1) c K -> W t (dc i c) K.
Proof.
move=> cc; case: i=> [i|] /=.
- exact (aer_fit_differentiation_bound i cc).
exact (aer_fit_wiener_order (le_refl _) (aer_fit_wiener_nonnegative cc)
  (@aer_fit_wiener_zero R m t)).
Qed.

(** Source for [aer_fit_product_partial]: blueprint eq:ce:inverse.
    Include terms of lower order in the first product formula. *)
Lemma aer_fit_product_partial (t : int) i c a K A :
  W (`|t|+1) c K -> W (t+1) a A ->
  D i (mul c a) = (fun k => mul (dc i c) a k+mul c (D i a) k).
Proof.
move=> cc ac; case: i=> [i|] /=.
- exact (aer_fit_multiply_leibniz i cc ac).
by apply: funext=> k; rewrite (aer_fit_zero_multiply ac) add0r.
Qed.

(** Source for [aer_fit_first_commutator]: blueprint eq:ce:inverse.
    Collect the terms in which at least one of the two
    derivatives lands on the cut-off. *)
Definition aer_fit_first_commutator i j c a (k : L) :=
  mul (dc i (dc j c)) a k +
  (mul (dc j c) (D i a) k+mul (dc i c) (D j a) k).
Local Notation U := aer_fit_first_commutator.

(** Source for [aer_fit_second_commutator]: blueprint eq:ce:inverse.
    The second commutator contains no derivative of the input. *)
Definition aer_fit_second_commutator i j c a (k : L) :=
  mul (dc j c) (mul (dc i c) a) k+mul (dc i c) (mul (dc j c) a) k.
Local Notation V := aer_fit_second_commutator.

(** Source for [aer_fit_first_identity]: blueprint eq:ce:inverse.
    The first commutator is of order at most one. *)
Theorem aer_fit_first_identity t i j c a K A :
  W (`|t|+2) c K -> W (t+2) a A ->
  D i (D j (mul c a)) =
    (fun k => mul c (D i (D j a)) k+U i j c a k).
Proof.
move=> cc ac.
have cn : W (`|t|+1+1) c K by rewrite -addrA.
have an : W (t+1+1) a A by rewrite -addrA.
have more : W (`|t+1|+1) c K.
  apply: (aer_fit_wiener_order _ (le_refl _) cn).
  rewrite lerD2r; have := ler_normD t 1; by rewrite normr1.
have low (s : int) : s+1 <= s+1+1 by rewrite lerDl ler01.
have c0 := aer_fit_wiener_order (low _) (le_refl _) cn.
have a0 := aer_fit_wiener_order (low _) (le_refl _) an.
have d1 := aer_fit_on_cutoff_bound j cn.
have d2 := aer_fit_partial_bound j an.
have add g h : D i (fun k => g k+h k) = (fun k => D i g k+D i h k).
  by case: i=> [p|] //; exact: aer_fit_differentiate_add.
rewrite (aer_fit_product_partial j more an) add
  (aer_fit_product_partial i d1 a0) (aer_fit_product_partial i c0 d2).
by apply: funext=> k; rewrite /U; ring.
Qed.

(** Source for [aer_fit_first_bound]: blueprint eq:ce:inverse.
    Only one order of the input enters the estimate. *)
Theorem aer_fit_first_bound t i j c a K A :
  W (`|t|+2) c K -> W (t+1) a A -> W t (U i j c a) (3*K*A).
Proof.
move=> cc ac.
have cn : W (`|t|+1+1) c K by rewrite -addrA.
have d1 := aer_fit_on_cutoff_bound j cn.
have d2 := aer_fit_on_cutoff_bound i d1.
have low (s : int) : s <= s+1 by rewrite lerDl ler01.
have a0 := aer_fit_wiener_order (low _) (le_refl _) ac.
have c1 := aer_fit_wiener_order (low _) (le_refl _) cn.
have first := aer_fit_multiply_bound d2 a0.
have side p q := aer_fit_multiply_bound (aer_fit_on_cutoff_bound p c1)
  (aer_fit_partial_bound q ac).
have price : 3*K*A = K*A+(K*A+K*A) by ring.
rewrite price; exact (aer_fit_wiener_add first (aer_fit_wiener_add (side j i) (side i j))).
Qed.

(** Source for [aer_fit_second_price]: blueprint eq:ce:inverse.
    The second commutator preserves the input order. *)
Theorem aer_fit_second_price t i j c a K A :
  W (`|t|+1) c K -> W t a A -> W t (V i j c a) (2*K*K*A).
Proof.
move=> cc ac.
have side p q := aer_fit_multiply_bound (aer_fit_on_cutoff_bound p cc)
  (aer_fit_multiply_bound (aer_fit_on_cutoff_bound q cc) ac).
have price : 2*K*K*A = K*(K*A)+K*(K*A) by ring.
rewrite price; exact (aer_fit_wiener_add (side j i) (side i j)).
Qed.
End FitProductRule.
