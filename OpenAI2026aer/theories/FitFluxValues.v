(** OpenAI (2026), Lemma 7.1. The flux of a smooth projected moment *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter
  FitEvaluation FitValueSum FitLaplacian FitLeibniz FitAlgebraLaws FitAssociative FitProductValues FitMomentOperator.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitFluxValues.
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
Variable G : base.
Local Notation flux := (@aer_fit_moment_flux R m G).
Variable B : R.
Hypothesis gb : forall i j, W (t+2) (G i j) B.
Local Notation d0 u i j := (d j (mul (G i j) u)).
Local Notation e0 u i j := (d i (d0 u i j)).


(** Source for [aer_fit_flux_bound]: blueprint ce:fit.
    One derivative is spent on the product of the metric
    and the projected density. *)
Lemma aer_fit_flux_bound a A i :
  W (t+2) a A -> W (t+1) (flux a i) (M*(B*A)).
Proof.
move=> ac.
have high : 0 <= t+2 by rewrite addr_ge0.
have each j : W (t+1) (d0 a i j) (B*A).
  apply: aer_fit_differentiation_bound; rewrite -addrA.
  exact (aer_fit_multiply_smooth high (gb i j) ac).
have all := @aer_fit_wiener_uniform_sum R m [the finType of 'I_m] (t+1)
  (fun j => d0 a i j) _ each.
by rewrite card_ord in all.
Qed.

(** Source for [aer_fit_flux_value]: blueprint ce:fit.
    Evaluation commutes with the finite contraction. *)
Lemma aer_fit_flux_value a A i x :
  W (t+2) a A ->
  V (flux a i) x = \sum_(j<m) V (d0 a i j) x.
Proof.
move=> ac.
have high : 0 <= t+2 by rewrite addr_ge0.
have mid : 0 <= t+1 by rewrite addr_ge0.
apply: (@aer_fit_uniform_value_sum R m _ mid [the finType of 'I_m]
  (fun j => d0 a i j) (B*A) x)=> j.
apply: aer_fit_differentiation_bound; rewrite -addrA.
exact (aer_fit_multiply_smooth high (gb i j) ac).
Qed.

(** Source for [aer_fit_flux_derivative]: blueprint ce:fit.
    The derivative of one row is the sum of the mixed
    derivatives of its entries. *)
Lemma aer_fit_flux_derivative a A i x :
  W (t+2) a A ->
  V (d i (flux a i)) x = \sum_(j<m) V (e0 a i j) x.
Proof.
move=> ac.
have high : 0 <= t+2 by rewrite addr_ge0.
rewrite /flux aer_fit_differentiate_sum.
apply: (@aer_fit_uniform_value_sum R m t tp [the finType of 'I_m]
  (fun j => e0 a i j) (B*A) x)=> j.
apply: aer_fit_differentiation_bound.
apply: aer_fit_differentiation_bound; rewrite -addrA.
exact (aer_fit_multiply_smooth high (gb i j) ac).
Qed.

(** Source for [aer_fit_flux_product]: blueprint ce:fit.
    The derivative falling on the smooth quotient gives
    the inverse metric applied to its gradient. *)
Theorem aer_fit_flux_product a b A D i x :
  W (t+2) a A -> W (t+2) b D ->
  V (flux (mul a b) i) x =
    V (flux a i) x*V b x+V a x*(\sum_(j<m) V (G i j) x*V (d j b) x).
Proof.
move=> ac bc.
have high : 0 <= t+2 by rewrite addr_ge0.
have mid : 0 <= t+1 by rewrite addr_ge0.
have down : t+1 <= t+2 by rewrite lerD2l.
have b1 := aer_fit_wiener_order down (le_refl _) bc.
rewrite (aer_fit_flux_value _ _ (aer_fit_multiply_smooth high ac bc))
  (aer_fit_flux_value _ _ ac) mulr_suml mulr_sumr -big_split /=.
apply: eq_bigr=> j _.
have gc := gb i j.
have g1 := aer_fit_wiener_order down (le_refl _) (aer_fit_multiply_smooth high gc ac).
rewrite (aer_fit_regroup_product high gc ac bc)
  (aer_fit_product_gradient tp _ _ g1 b1) (aer_fit_value_multiply x high gc ac).
by ring.
Qed.

(** Source for [aer_fit_flux_product_pair]: blueprint ce:fit.
    The coordinate formula has two different mixed terms
    before summation. *)
Lemma aer_fit_flux_product_pair a b A D i j x :
  W (t+2) a A -> W (t+2) b D ->
  V (e0 (mul a b) i j) x =
    V (e0 a i j) x*V b x+V (d0 a i j) x*V (d i b) x+
    (V (d i (mul (G i j) a)) x*V (d j b) x+
      V (G i j) x*V a x*V (d i (d j b)) x).
Proof.
move=> ac bc.
have high : 0 <= t+2 by rewrite addr_ge0.
have gc := gb i j.
rewrite (aer_fit_regroup_product high gc ac bc)
  (aer_fit_product_hessian tp _ _ _ (aer_fit_multiply_smooth high gc ac) bc).
by rewrite (aer_fit_value_multiply x high gc ac).
Qed.
End FitFluxValues.
