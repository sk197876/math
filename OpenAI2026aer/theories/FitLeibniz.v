(** OpenAI (2026), Lemma 7.1. Differentiating a product of a coefficient and a distribution *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitLeibniz.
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

(** Source for [aer_fit_differentiate_add]: blueprint
    eq:ce:inverse. Differentiation commutes with addition. *)
Lemma aer_fit_differentiate_add i a b :
  d i (fun k => a k+b k) = (fun k => d i a k+d i b k).
Proof. by apply: funext=> k; rewrite /d mulrDr. Qed.

(** Source for [aer_fit_differentiate_scale]: blueprint
    eq:ce:inverse. A constant factor commutes with differentiation. *)
Lemma aer_fit_differentiate_scale i a z :
  d i (fun k => z*a k) = (fun k => z*d i a k).
Proof. by apply: funext=> k; rewrite /d mulrCA. Qed.

(** Source for [aer_fit_differentiate_swap]: blueprint
    eq:ce:inverse. Coordinate derivatives commute at all orders. *)
Lemma aer_fit_differentiate_swap i j a : d i (d j a) = d j (d i a).
Proof. by apply: funext=> k; rewrite /d mulrCA. Qed.

(** Source for [aer_fit_multiply_leibniz]: blueprint
    eq:ce:inverse. The first factor has one more derivative than
    needed to multiply the differentiated distribution. *)
Theorem aer_fit_multiply_leibniz t i a b A B :
  W (`|t|+1) a A -> W (t+1) b B ->
  d i (mul a b) = (fun k => mul (d i a) b k+mul a (d i b) k).
Proof.
move=> ac bc; apply: funext=> k.
have one : `|t+1| <= `|t|+1 by have := ler_normD t 1; rewrite normr1.
have ac' := aer_fit_wiener_order one (le_refl _) ac.
have low (s : int) : s <= s+1 by rewrite lerDl ler01.
have ac0 := aer_fit_wiener_order (low _) (le_refl _) ac.
have bc0 := aer_fit_wiener_order (low _) (le_refl _) bc.
have ad := aer_fit_differentiation_bound i ac.
have bd := aer_fit_differentiation_bound i bc.
have left := aer_fit_sum_left (ii*emb (nu k i)) (aer_fit_multiply_sum k ac' bc).
have right := aer_fit_sum_add gn (aer_fit_multiply_sum k ad bc0)
  (aer_fit_multiply_sum k ac0 bd).
have same : (fun j => ii*emb (nu k i)*(a j*b (k-j))) =
    (fun j => d i a j*b (k-j)+a j*d i b (k-j)).
  apply: funext=> j; rewrite /d !ffunE intrB rmorphB; ring.
rewrite same in left.
exact (aer_fit_sum_unique gn left right).
Qed.

(** Source for [aer_fit_multiply_second]: blueprint
    eq:ce:inverse. Two applications of the product rule identify
    the terms where a derivative lands on the cut-off. *)
Theorem aer_fit_multiply_second t i j a b A B :
  W (`|t|+2) a A -> W (t+2) b B ->
  d i (d j (mul a b)) = (fun k =>
    mul (d i (d j a)) b k+mul (d j a) (d i b) k+
    (mul (d i a) (d j b) k+mul a (d i (d j b)) k)).
Proof.
move=> ac bc.
have an : W (`|t|+1+1) a A by rewrite -addrA.
have bn : W (t+1+1) b B by rewrite -addrA.
have ac' : W (`|t+1|+1) a A.
  apply: (aer_fit_wiener_order _ (le_refl _) an).
  rewrite lerD2r; have := ler_normD t 1; by rewrite normr1.
have low (s : int) : s+1 <= s+1+1 by rewrite lerDl ler01.
have ac0 := aer_fit_wiener_order (low _) (le_refl _) an.
have bc0 := aer_fit_wiener_order (low _) (le_refl _) bn.
have ad := aer_fit_differentiation_bound j an.
have bd := aer_fit_differentiation_bound j bn.
rewrite (aer_fit_multiply_leibniz j ac' bn) aer_fit_differentiate_add.
by rewrite (aer_fit_multiply_leibniz i ad bc0)
  (aer_fit_multiply_leibniz i ac0 bd).
Qed.
End FitLeibniz.
