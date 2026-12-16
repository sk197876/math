(** OpenAI (2026), Lemma 7.1. Commuting the lower order terms with a cut-off *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitLeibniz FitSecondOrder FitCommuting FitProductRule.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitRepeatedRule.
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
Variables (t : int) (c : coeff) (K : R).
Hypothesis cc : W (`|t|+2) c K.

(** Source for [aer_fit_second_identity]: blueprint eq:ce:inverse.
    Applying the first commutator to a cut-off times the input
    produces a second commutator of order zero. *)
Theorem aer_fit_second_identity i j a A :
  W (t+1) a A ->
  U i j c (mul c a) = (fun k => mul c (U i j c a) k+V i j c a k).
Proof.
move=> ac.
have low (s : int) : s <= s+1 by rewrite lerDl ler01.
have cn : W (`|t|+1+1) c K by rewrite -addrA.
have c1 := aer_fit_wiener_order (low _) (le_refl _) cn.
have cb := aer_fit_wiener_order (low _) (le_refl _) c1.
have ch p := aer_fit_on_cutoff_bound p c1.
have cj := aer_fit_on_cutoff_bound i (aer_fit_on_cutoff_bound j cn).
have a0 := aer_fit_wiener_order (low _) (le_refl _) ac.
have dj p := aer_fit_partial_bound p ac.
have side p q : mul (dc p c) (D q (mul c a)) =
    (fun k => mul (dc p c) (mul (dc q c) a) k+mul c (mul (dc p c) (D q a)) k).
  by rewrite (aer_fit_product_partial q c1 ac)
    (aer_fit_multiply_add (ch p) (aer_fit_multiply_bound (ch q) a0)
      (aer_fit_multiply_bound cb (dj q)))
    (aer_fit_multiply_interchange (ch p) cb (dj q)).
have first := aer_fit_multiply_bound cj a0.
have term p q := aer_fit_multiply_bound (ch p) (dj q).
rewrite /U /V (aer_fit_multiply_interchange cj cb a0) (side j i) (side i j).
rewrite (aer_fit_multiply_add cb first (aer_fit_wiener_add (term j i) (term i j)))
  (aer_fit_multiply_add cb (term j i) (term i j)).
by apply: funext=> k; ring.
Qed.

(** Source for [aer_fit_third_identity]: blueprint eq:ce:inverse.
    The second commutator consists of multipliers, so a further
    commutator vanishes identically. *)
Theorem aer_fit_third_identity i j a A :
  W t a A -> mul c (V i j c a) = V i j c (mul c a).
Proof.
move=> ac.
have low (s : int) : s <= s+1 by rewrite lerDl ler01.
have cn : W (`|t|+1+1) c K by rewrite -addrA.
have c1 := aer_fit_wiener_order (low _) (le_refl _) cn.
have cb := aer_fit_wiener_order (low _) (le_refl _) c1.
have ch p := aer_fit_on_cutoff_bound p c1.
have term p := aer_fit_multiply_bound (ch p) ac.
have two p q := aer_fit_multiply_bound (ch p) (term q).
have side p q : mul c (mul (dc p c) (mul (dc q c) a)) =
    mul (dc p c) (mul (dc q c) (mul c a)).
  by rewrite (aer_fit_multiply_interchange cb (ch p) (term q))
    (aer_fit_multiply_interchange cb (ch q) ac).
by rewrite /V (aer_fit_multiply_add cb (two j i) (two i j)) (side j i) (side i j).
Qed.
End FitRepeatedRule.
