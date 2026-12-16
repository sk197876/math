(** OpenAI (2026), Lemma 7.1. Distributional divergence of the projected tensor *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitSynthesis FitCharacter FitLattice.
From Federer Require Import GrassmannAbbreviations.
From OpenAI2026aer Require Import FitLaplacian FitLeibniz FitEvaluation FitMonomial FitAction FitDirectional FitIncrement.
From OpenAI2026aer Require Import FitModulationDerivative.
From OpenAI2026aer Require Import FitIntegratedSeries FitAlgebraLaws FitCommuting FitEqual.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitWeakDivergence.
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
Local Notation Q := ((m+2)%:Z).
Local Notation modulate := (@aer_fit_modulate R m).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation dir := (@aer_fit_direction R m).
Local Notation phase k i := (ii*emb (nu k i)).
Variable X : Type.
Variable A : (X -> C) -> C -> Prop.
Variable h : X -> E.
Local Notation freq := (@aer_fit_frequencies R m X A h).
Hypotheses (lin : aer_fit_linear_action A)
  (unique : forall f x y, A f x -> A f y -> x = y).
Local Notation integrated := (@aer_fit_integrated R m X A h).
Local Notation eqn := (@aer_fit_equal R m).
Local Notation t := (-Q-1).
Local Notation ord := [the finType of 'I_m].
Local Notation div u := (fun k => \sum_(i<m) d i (u i) k).


(** Source for [aer_fit_integrated_zero]: blueprint eq:ce:moment.
    A constant ambient variation has zero right hand side. *)
Lemma aer_fit_integrated_zero : integrated (fun _ => 0) (fun _ => 0).
Proof.
split; first by exists 0; exact: aer_fit_wiener_zero.
move=> c B bc k.
have high : W `|Q| c B by rewrite ger0_norm.
rewrite (aer_fit_multiply_zero high).
have same : (fun x => V c (h x)*(0*P (-k) (h x))) = (fun _ => 0)
  by apply: funext=> x; rewrite mul0r mulr0.
rewrite same; by have [zero _ _] := lin.
Qed.

(** Source for [aer_fit_weak_divergence]: blueprint eq:ce:moment.
    Adding the integration by parts formula in the base
    directions recovers the local divergence identity. *)
Theorem aer_fit_weak_divergence (q : 'I_m -> X -> C) (a : 'I_m -> coeff)
    (u : X -> C) b z B :
  W (Q+1+1) z B -> (forall i, integrated (q i) (a i)) ->
  integrated u b ->
  (forall k, A (fun x =>
    (\sum_(i<m) q i x*V (d i (modulate (-k) z)) (h x)) +
    u x*V (modulate (-k) z) (h x)) 0) ->
  eqn t z (div a) b.
Proof.
move=> zc qa ub identity.
have low : Q+1 <= Q+1+1 by rewrite lerDl ler01.
have z1 := aer_fit_wiener_order low (le_refl _) zc.
have z0 : W `|t| z B by rewrite -opprD normrN ger0_norm //; apply: addr_ge0.
have each i : exists M, W t (d i (a i)) M.
  have [[M ac] _] := qa i.
  exists M; apply: aer_fit_differentiation_bound; by rewrite subrK.
have [D dc] := choice each.
split.
- exists (\sum_(i<m) D i); exact (@aer_fit_wiener_sum R m ord t (fun i => d i (a i)) D dc).
- have [[M bc] _] := ub; exists M.
  have le : t <= -Q by rewrite lerBlDr lerDl ler01.
  exact (aer_fit_wiener_order le (le_refl _) bc).
rewrite (@aer_fit_multiply_finite R m ord (fun i => d i (a i)) D t z B z0 dc).
apply: funext=> k.
have derivatives i := @aer_fit_integrated_derivative R m X A h lin
  (q i) (a i) z B i k (qa i) zc.
have integral := @aer_fit_action_sum R X A lin _ (index_enum ord)
  (fun i x => q i x*V (d i (modulate (-k) z)) (h x))
  (fun i => -mul z (d i (a i)) k) derivatives.
have value := @aer_fit_integrated_value R m X A h u b z B k ub z1.
have [_ plus _] := lin.
have same := @unique _ _ _ (plus _ _ _ _ integral value) (identity k).
rewrite sumrN in same.
symmetry; apply/eqP; by rewrite -subr_eq0 addrC same.
Qed.
End FitWeakDivergence.
