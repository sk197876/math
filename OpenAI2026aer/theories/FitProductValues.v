(** OpenAI (2026), Lemma 7.1. The product rule for smooth projected moments *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter
  FitEvaluation FitValueSum FitLaplacian FitLeibniz FitAlgebraLaws FitAssociative.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitProductValues.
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
Local Notation d := (@aer_fit_differentiate R m).
Local Notation base := ('I_m -> 'I_m -> coeff).
Local Notation M := (m%:R:R).
Variable t : int.
Hypothesis tp : 0 <= t.


(** Source for [aer_fit_product_gradient]: blueprint ce:fit.
    Evaluate each term of the product rule separately. *)
Lemma aer_fit_product_gradient a b A B i x :
  W (t+1) a A -> W (t+1) b B ->
  V (d i (mul a b)) x = V (d i a) x*V b x+V a x*V (d i b) x.
Proof.
move=> ac bc.
have down : t <= t+1 by rewrite lerDl ler01.
have a0 := aer_fit_wiener_order down (le_refl _) ac.
have b0 := aer_fit_wiener_order down (le_refl _) bc.
have da := aer_fit_differentiation_bound i ac.
have db := aer_fit_differentiation_bound i bc.
have full : W (`|t|+1) a A by rewrite ger0_norm.
rewrite (aer_fit_multiply_leibniz i full bc)
  (aer_fit_value_add x tp (aer_fit_multiply_smooth tp da b0)
    (aer_fit_multiply_smooth tp a0 db)).
by rewrite (aer_fit_value_multiply x tp da b0) (aer_fit_value_multiply x tp a0 db).
Qed.

(** Source for [aer_fit_product_hessian]: blueprint ce:fit.
    Keep the two mixed derivatives separate until they are
    contracted with the symmetric metric. *)
Lemma aer_fit_product_hessian a b A B i j x :
  W (t+2) a A -> W (t+2) b B ->
  V (d i (d j (mul a b))) x =
    V (d i (d j a)) x*V b x+V (d j a) x*V (d i b) x+
    (V (d i a) x*V (d j b) x+V a x*V (d i (d j b)) x).
Proof.
move=> ac bc.
have low : t <= t+1 by rewrite lerDl ler01.
have down : t <= t+2 by rewrite lerDl.
have ac1 : W (t+1+1) a A by rewrite -addrA.
have bc1 : W (t+1+1) b B by rewrite -addrA.
have a0 := aer_fit_wiener_order down (le_refl _) ac.
have b0 := aer_fit_wiener_order down (le_refl _) bc.
have da u := aer_fit_wiener_order low (le_refl _) (aer_fit_differentiation_bound u ac1).
have db u := aer_fit_wiener_order low (le_refl _) (aer_fit_differentiation_bound u bc1).
have ha := aer_fit_differentiation_bound i (aer_fit_differentiation_bound j ac1).
have hb := aer_fit_differentiation_bound i (aer_fit_differentiation_bound j bc1).
have first := aer_fit_multiply_smooth tp ha b0.
have second := aer_fit_multiply_smooth tp (da j) (db i).
have third := aer_fit_multiply_smooth tp (da i) (db j).
have fourth := aer_fit_multiply_smooth tp a0 hb.
have full : W (`|t|+2) a A by rewrite ger0_norm.
rewrite (aer_fit_multiply_second i j full bc)
  (aer_fit_value_add x tp (aer_fit_wiener_add first second)
    (aer_fit_wiener_add third fourth))
  (aer_fit_value_add x tp first second) (aer_fit_value_add x tp third fourth).
by rewrite (aer_fit_value_multiply x tp ha b0) (aer_fit_value_multiply x tp a0 hb)
  (aer_fit_value_multiply x tp (da i) (db j))
  (aer_fit_value_multiply x tp (da j) (db i)).
Qed.

(** Source for [aer_fit_regroup_product]: blueprint ce:fit.
    Combine the metric and the density before multiplying by
    a component of the displacement. *)
Lemma aer_fit_regroup_product g a b G A B :
  W t g G -> W t a A -> W t b B -> mul g (mul a b) = mul (mul g a) b.
Proof.
move=> gc ac bc; apply: funext=> k.
have gm : W `|t| g G by rewrite ger0_norm.
have am : W `|t| a A by rewrite ger0_norm.
exact (aer_fit_multiply_associative gm am bc k).
Qed.

(** Source for [aer_fit_uniform_value_sum]: blueprint ce:fit.
    A common norm bound suffices to evaluate a finite sum. *)
Lemma aer_fit_uniform_value_sum (I : finType) (a : I -> coeff) A x :
  (forall i, W t (a i) A) ->
  V (fun k => \sum_i a i k) x = \sum_i V (a i) x.
Proof. exact (@aer_fit_value_sum R m t tp I a (fun _ => A) x). Qed.
End FitProductValues.
