(** OpenAI (2026), Lemma 7.1. An inverse for the smooth density on a smaller patch *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase FitPhaseRemainder FitLaplacian FitIncrement FitDirectional FitEvaluation FitResolvent FitMonomial FitInterpolation
  FitOscillation FitGradient.
From Federer Require Import EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric FiniteCoordinates.
From Federer Require Import GrassmannAbbreviations ComplexModulusFiniteSum.
From OpenAI2026aer Require Import FitDensityInterpolation FitDensityAnchor.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitPairDivision.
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
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation NO := (inner_norm ip).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation phase := (@aer_fit_phase R).
Local Notation freq k h := (\sum_(i<m) nu k i*(h : E) i).
Local Notation dir := (@aer_fit_direction R m).
Local Notation e := (@coordinate_basis R m).
Local Notation cst := (@aer_fit_constant R m).
Local Notation cube := (@aer_fit_cube R m).
Local Notation Q := ((m+2)%:Z).
Local Notation M := (m%:R:R).
Local Notation sub a b := (fun k => a k-b k).
Variables (s T : int) (A B L0 : R).
Hypotheses (sp : s <= 0) (tp : 1 <= T) (low : `|s| <= T)
  (ap : 0 <= A) (bp : 0 < B) (lp : 0 < L0).


(** Source for [aer_fit_pair_division]: blueprint eq:ce:moment.
    A single mass test provides the lower bound. Interpolate
    the weak gradient estimate before taking the reciprocal,
    with one order to spare. *)
Theorem aer_fit_pair_division :
  exists delta, 0 < delta /\ forall a u v z eta (U r : R),
    W (T+1) a A -> W s u U -> W (T+1) v B -> W (T+1) z B -> W (T+1) eta B ->
    r <= 1 ->
    (forall x, cube x -> V v x != 0 -> NO x <= r) ->
    (forall x, NO x <= r -> V eta x = 1) ->
    mul z v = z -> L0 <= N (mul z u 0) ->
    W s (mul z (sub u a)) delta ->
    (forall i, W (s-1) (mul eta (d i a)) delta) ->
    exists e, W T e (2*(2*B/L0)) /\
      forall w H, W T w H -> mul w v = w -> mul w (mul a e) = w.
Proof.
have eps : 0 < L0/4/B by rewrite !divr_gt0.
have sp0 : s-1 <= 0 by apply: le_trans _ sp; rewrite lerBlDr lerDl ler01.
have [d0 [dp rule]] := @aer_fit_density_interpolation R m (s-1) T A B (L0/4/B)
  sp0 tp ap bp eps.
pose delta := Num.min d0 (L0/4).
have p4 : 0 < L0/4 by rewrite divr_gt0.
exists delta; split; first by rewrite /delta lt_min dp p4.
move=> a u v z eta U r ac uc vc zc ec rp support plateau inside lower close grad.
have weak i : W (s-1) (mul eta (d i a)) d0.
  have le : delta <= d0 by rewrite /delta ge_min lexx.
  exact (aer_fit_wiener_order (le_refl _) le (grad i)).
have flat := rule a v eta r ac vc ec rp support plateau weak.
have pos := le_trans ler01 tp.
have hi : T <= T+1 by rewrite lerDl ler01.
have ac0 := aer_fit_wiener_order hi (le_refl _) ac.
have vc0 := aer_fit_wiener_order hi (le_refl _) vc.
have zc0 := aer_fit_wiener_order hi (le_refl _) zc.
have z0 := aer_fit_wiener_order low (le_refl _) zc0.
have ua := aer_fit_wiener_order (le_trans sp pos) (le_refl _) ac0.
have price : B*(L0/4/B) = L0/4 by rewrite mulrC divfK ?lt0r_neq0.
have small : delta+B*(L0/4/B) <= L0/2.
  have le : delta <= L0/4 by rewrite /delta ge_min lexx orbT.
  rewrite price; lra.
apply: (@aer_fit_density_division R m T pos s a u v z (V a 0) A U B B delta
  (L0/4/B) L0 ac0 vc0 zc0 z0 ua uc bp lp inside lower close flat small).
rewrite mulrAC -[2*B*_]mulrA price.
by rewrite ler_pdivrMr //; lra.
Qed.
End FitPairDivision.
