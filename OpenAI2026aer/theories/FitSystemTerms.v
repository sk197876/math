(** OpenAI (2026), Lemma 7.1. Commutators of the full second-order system *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitLeibniz FitSecondOrder FitCommuting FitProductRule FitRepeatedRule FitRows.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitSystemTerms.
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
Local Notation value a j r := (a (source j r)).
Local Notation principal a j r := (D (p j r) (D (q j r) (value a j r))).
Local Notation first a j r := (U (p j r) (q j r) b (value a j r)).
Local Notation second a j r := (V (p j r) (q j r) b (value a j r)).

(** Source for [aer_fit_system_first]: blueprint eq:ce:inverse.
    Sum the first commutators with precisely the given coefficients. *)
Definition aer_fit_system_first (a : field) := rows (fun j r => first a j r).
Local Notation G := aer_fit_system_first.

(** Source for [aer_fit_system_second]: blueprint eq:ce:inverse.
    The second commutator is a matrix of multipliers. *)
Definition aer_fit_system_second (a : field) := rows (fun j r => second a j r).
Local Notation H := aer_fit_system_second.

Variables (t : int) (eps K : R).
Hypotheses (smooth : forall j r, W `|t| (c j r) eps)
  (bc : W (`|t|+2) b K).

(** Source for [aer_fit_multiplier_bounds]: blueprint
    eq:ce:inverse. Two spare orders suffice for both commutators. *)
Lemma aer_fit_multiplier_bounds : W `|t| b K /\ W (`|t|+1) b K.
Proof.
have low (s : int) : s <= s+1 by rewrite lerDl ler01.
have full : W (`|t|+1+1) b K by rewrite -addrA.
have next := aer_fit_wiener_order (low _) (le_refl _) full.
exact (conj (aer_fit_wiener_order (low _) (le_refl _) next) next).
Qed.

(** Source for [aer_fit_system_first_bound]: blueprint eq:ce:inverse.
    The first commutator loses only one order. *)
Lemma aer_fit_system_first_bound a A :
  S (t+1) a A -> S t (G a) (#|I|%:R*eps*(3*K*A)).
Proof.
move=> ac.
apply: (@aer_fit_rows_bound R m J I t c eps smooth (fun j r => first a j r) _)=> j r.
exact (aer_fit_first_bound _ _ bc (ac _)).
Qed.

(** Source for [aer_fit_system_second_bound]: blueprint eq:ce:inverse.
    The second commutator preserves the order. *)
Lemma aer_fit_system_second_bound a A :
  S t a A -> S t (H a) (#|I|%:R*eps*(2*K*K*A)).
Proof.
move=> ac.
apply: (@aer_fit_rows_bound R m J I t c eps smooth (fun j r => second a j r) _)=> j r.
exact (aer_fit_second_price _ _ aer_fit_multiplier_bounds.2 (ac _)).
Qed.

(** Source for [aer_fit_system_first_identity]: blueprint eq:ce:inverse.
    Moving the cut-off across the equation gives the first
    commutator exactly, including terms of lower order. *)
Theorem aer_fit_system_first_identity a A :
  S (t+2) a A -> P (B a) = (fun j k => B (P a) j k+G a j k).
Proof.
move=> ac.
have low : t+1 <= t+2 by rewrite lerD2l.
have ac0 l := aer_fit_wiener_order low (le_refl _) (ac l).
apply: (@aer_fit_rows_identity R m J I t c eps smooth b K aer_fit_multiplier_bounds.1
  (fun j r => principal (B a) j r) (fun j r => principal a j r)
  (fun j r => first a j r) A (3*K*A)).
- by move=> j r; exact (aer_fit_partial_pair _ _ (ac _)).
- by move=> j r; exact (aer_fit_first_bound _ _ bc (ac0 _)).
by move=> j r; exact (aer_fit_first_identity _ _ bc (ac _)).
Qed.

(** Source for [aer_fit_system_second_identity]: blueprint
    eq:ce:inverse. Commuting the first error term gives the
    second, zeroth-order error. *)
Theorem aer_fit_system_second_identity a A :
  S (t+1) a A -> G (B a) = (fun j k => B (G a) j k+H a j k).
Proof.
move=> ac.
have low : t <= t+1 by rewrite lerDl ler01.
have ac0 l := aer_fit_wiener_order low (le_refl _) (ac l).
apply: (@aer_fit_rows_identity R m J I t c eps smooth b K aer_fit_multiplier_bounds.1
  (fun j r => first (B a) j r) (fun j r => first a j r)
  (fun j r => second a j r) (3*K*A) (2*K*K*A)).
- by move=> j r; exact (aer_fit_first_bound _ _ bc (ac _)).
- by move=> j r; exact (aer_fit_second_price _ _ aer_fit_multiplier_bounds.2 (ac0 _)).
by move=> j r; exact (aer_fit_second_identity bc _ _ (ac _)).
Qed.

(** Source for [aer_fit_system_third_identity]: blueprint
    eq:ce:inverse. The third commutator vanishes. *)
Theorem aer_fit_system_third_identity a A :
  S t a A -> B (H a) = H (B a).
Proof.
move=> ac.
have bound j r := aer_fit_second_price (p j r) (q j r)
  aer_fit_multiplier_bounds.2 (ac (source j r)).
rewrite /H (@aer_fit_rows_commute R m J I t c eps smooth b K
  aer_fit_multiplier_bounds.1 (fun j r => second a j r) _ bound).
apply: funext=> j; apply: funext=> k; apply: eq_bigr=> r _.
by rewrite (aer_fit_third_identity bc (p j r) (q j r) (ac (source j r))).
Qed.
End FitSystemTerms.
