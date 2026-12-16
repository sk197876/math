(** OpenAI (2026), Lemma 7.1. Interior powers for a homogeneous elliptic system *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitLeibniz FitSecondOrder FitCommuting FitProductRule FitRepeatedRule FitRows FitSystemTerms
  FitCommutator FitLevel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitSystemPower.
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
Variables (J : Type) (I : finType).
Local Notation field := (J -> coeff).
Local Notation S := (@aer_fit_system R m J).
Variables (source : J -> I -> J) (p q : J -> I -> idx) (c : J -> I -> coeff).
Local Notation P := (@aer_fit_second_order R m J I source p q c).
Local Notation rows := (@aer_fit_rows R m J I c).
Variable b : coeff.
Local Notation B := (@aer_fit_cut_system R m J b).
Local Notation G := (@aer_fit_system_first R m J I source p q c b).
Local Notation H := (@aer_fit_system_second R m J I source p q c b).
Local Notation mix := (@aer_fit_combination R m J).
Local Notation pairs := aer_fit_pairs.
Variables (s : int) (d0 : nat) (T : int) (eps K : R).
Local Notation high := (`|s|+d0%:Z+4).
Hypotheses (bottom : `|s|+2 <= T) (smooth : forall j r, W T (c j r) eps)
  (bc : W high b K).

(** Source for [aer_fit_system_price]: blueprint eq:ce:inverse.
    Restrict the coefficient bound to the exact orders needed
    in the system and its commutators. *)
Lemma aer_fit_system_price (t : int) :
  `|t| <= T -> `|t|+2 <= high ->
  (forall j r, W `|t| (c j r) eps) /\ W (`|t|+2) b K.
Proof.
move=> low lo.
split; last exact (aer_fit_wiener_order lo (le_refl _) bc).
by move=> j r; exact (aer_fit_wiener_order low (le_refl _) (smooth j r)).
Qed.

Variable a : field.
Variable M : R.
Hypothesis ac : S s a M.
Local Notation x n := (iter n B a).

(** Source for [aer_fit_system_power_bound]: blueprint
    eq:ce:inverse. Every power is at least as regular as the
    original input, so all identities make sense before
    establishing the stronger interior estimates. *)
Lemma aer_fit_system_power_bound n : S s (x n) (K^+n*M).
Proof.
have [level _ _] := aer_fit_start_margin s d0.
have low : `|s| <= high by apply: le_trans _ level; rewrite lerDl.
have b0 := aer_fit_wiener_order low (le_refl _) bc.
elim: n=> [|n ih].
- by rewrite expr0 mul1r.
rewrite exprS -mulrA.
exact (aer_fit_cut_system_bound b0 ih).
Qed.

(** Source for [aer_fit_system_power]: blueprint eq:ce:inverse.
    A single interior cut-off that kills the residual suffices
    for the full iteration at all subsequent powers. *)
Theorem aer_fit_system_power :
  (forall j k, B (P a) j k = 0) ->
  forall n : nat, P (x n.+1) = mix n.+1 (pairs n.+1) (G (x n)) (H (x n.-1)).
Proof.
move=> zero0.
have [s0 s1 s2] := aer_fit_start_margin s d0.
have [q0 q1 q2] := @aer_fit_initial_coefficients s T bottom.
have [c0 b0] := @aer_fit_system_price s q0 s0.
have [c1 b1] := @aer_fit_system_price (s-1) q1 s1.
have [c2 b2] := @aer_fit_system_price (s-2) q2 s2.
have bound := aer_fit_system_power_bound.
have level1 n : S (s-1+1) (x n) (K^+n*M) by rewrite subrK; exact (bound _).
have level2 n : S (s-2+2) (x n) (K^+n*M) by rewrite subrK; exact (bound _).
apply: (@aer_fit_power_equation R m J P B G H a (s-1) zero0).
- move=> n j k.
  have id := @aer_fit_system_first_identity R m J I source p q c b
    (s-2) eps K c2 b2 _ _ (level2 n).
  by rewrite iterS id.
- move=> n j k.
  have id := @aer_fit_system_second_identity R m J I source p q c b
    (s-1) eps K c1 b1 _ _ (level1 n).
  by rewrite iterS id.
- move=> n.
  exact (@aer_fit_system_third_identity R m J I source p q c b s eps K
    c0 b0 _ _ (bound n)).
- move=> n; exists (#|I|%:R*eps*(3*K*(K^+n*M))).
  exact (@aer_fit_system_first_bound R m J I source p q c b (s-1) eps K
    c1 b1 _ _ (level1 n)).
- move=> n; exists (#|I|%:R*eps*(2*K*K*(K^+n*M))).
  have low : s-1 <= s by rewrite lerBlDr lerDl ler01.
  have weak j := aer_fit_wiener_order low (le_refl _) (bound n j).
  exact (@aer_fit_system_second_bound R m J I source p q c b (s-1) eps K
    c1 b1 _ _ weak).
move=> l r f g A D fc gc.
have low : `|s-1| <= high by apply: le_trans _ s1; rewrite lerDl.
exact (aer_fit_cut_combination l r (aer_fit_wiener_order low (le_refl _) bc) fc gc).
Qed.
End FitSystemPower.
