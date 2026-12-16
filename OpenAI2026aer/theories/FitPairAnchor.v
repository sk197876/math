(** OpenAI (2026), Lemma 7.1. A common threshold for the mass test and the gradient *)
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
From OpenAI2026aer Require Import FitDensityInterpolation FitDensityAnchor FitPairDivision.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitPairAnchor.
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
Variables (s T : int) (A B L0 P0 D0 : R).


(** Source for [aer_fit_small_factor]: blueprint eq:ce:moment.
    A fixed multiplicative loss can be paid by decreasing
    the amplitude. *)
Lemma aer_fit_small_factor (C0 r : R) :
  0 < r -> exists e, 0 < e /\ forall x, 0 <= x <= e -> C0*x <= r.
Proof.
move=> rp.
have den : 0 < `|C0|+1 by have := normr_ge0 C0; lra.
exists (r/(`|C0|+1)); split; first by rewrite divr_gt0.
move=> x /andP[xp bound].
rewrite ler_pdivlMr // in bound.
rewrite mulrC; apply: le_trans _ bound.
apply: ler_wpM2l=> //.
apply: le_trans (ler_norm _) _; by rewrite lerDl ler01.
Qed.

(** Source for [aer_fit_pair_anchor]: blueprint eq:ce:moment.
    The local mass test and the estimates for the gradient
    have to hold on the same patch. Their constants can
    be fixed before the amplitude and the slope. *)
Definition aer_fit_pair_anchor (eps : R) :=
  forall a u v z eta (U r h error : R),
    W (T+1) a A -> W s u U -> W (T+1) v B -> W (T+1) z B -> W (T+1) eta B ->
    r <= 1 ->
    (forall x, cube x -> V v x != 0 -> NO x <= r) ->
    (forall x, NO x <= r -> V eta x = 1) ->
    mul z v = z -> L0 <= N (mul z u 0) ->
    0 <= h <= eps -> 0 <= error <= eps ->
    W s (mul z (sub u a)) (P0*h) ->
    (forall i, W (s-1) (mul eta (d i a)) (D0*(h+error))) ->
    exists e, W T e (2*(2*B/L0)) /\
      forall w H, W T w H -> mul w v = w -> mul w (mul a e) = w.

(** Source for [aer_fit_pair_anchor_small]: blueprint eq:ce:moment.
    Division only needs a small error in the negative
    norm and a strictly positive lower bound for one
    localised Fourier coefficient. *)
Theorem aer_fit_pair_anchor_small :
  s <= 0 -> 1 <= T -> `|s| <= T -> 0 < B -> 0 < L0 ->
  exists eps, 0 < eps /\ aer_fit_pair_anchor eps.
Proof.
move=> sp tp low bp lp.
have [r0 [rp rule]] := @aer_fit_pair_division R m s T `|A| B L0
  sp tp low (normr_ge0 _) bp lp.
have [e0 [p0 h0]] := aer_fit_small_factor P0 rp.
have [e1 [p1 h1]] := aer_fit_small_factor D0 rp.
exists (Num.min e0 (e1/2)); split; first by rewrite lt_min p0 divr_gt0.
move=> a u v z eta U r h error ac uc vc zc ec one support plateau inner lower.
move=> /andP[hp hs] /andP[dp ds] close grad.
have ac0 := aer_fit_wiener_order (le_refl _) (ler_norm _) ac.
apply: (rule a u v z eta U r ac0 uc vc zc ec one support plateau inner lower).
- have small : 0 <= h <= e0.
    by apply/andP; split=> //; apply: le_trans hs _; rewrite ge_min lexx.
  exact (aer_fit_wiener_order (le_refl _) (h0 h small) close).
have small : 0 <= h+error <= e1.
  apply/andP; split; first exact (addr_ge0 hp dp).
  have le : Num.min e0 (e1/2) <= e1/2 by rewrite ge_min lexx orbT.
  apply: le_trans (lerD (le_trans hs le) (le_trans ds le)) _; lra.
by move=> i; exact (aer_fit_wiener_order (le_refl _) (h1 _ small) (grad i)).
Qed.
End FitPairAnchor.
