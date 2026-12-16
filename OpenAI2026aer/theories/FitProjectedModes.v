(** OpenAI (2026), Lemma 7.1. Weights for the vertical and horizontal projected moments *)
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
From OpenAI2026aer Require Import FitPrincipal FitResolvent.
From OpenAI2026aer Require Import FitIntegratedArithmetic FitProjectedFlux.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitProjectedModes.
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
Variable J : finType.
Local Notation flow := (J -> 'I_m -> coeff).
Local Notation drift := (J -> J -> 'I_m -> coeff).
Local Notation F0 := (@aer_fit_admits R m).
Local Notation raw := (J -> 'I_m -> X -> C).
Variables (Z : drift) (G : flow) (H : 'I_m -> 'I_m -> coeff)
  (B S : flow).
Variables (U : 'I_m -> 'I_m -> X -> C) (Y D : raw).
Local Notation defect := (@aer_fit_flux_defect R m J Z G H S).
Hypotheses (hc : forall i j, integrated (U i j) (H i j))
  (bc : forall r i, integrated (Y r i) (B r i))
  (sc : forall r i, integrated (D r i) (S r i))
  (gc : forall r i, F0 (Q+1) (G r i)).


(** Source for [aer_fit_projected_normal]: blueprint eq:ce:moment.
    Compute the projection of the normal row before taking
    the weak divergence. *)
Theorem aer_fit_projected_normal :
  (forall r j x, D r j x = Y r j x-(\sum_(i<m) V (G r i) (h x)*U i j x)) ->
  forall r j k, S r j k = B r j k-(\sum_(i<m) mul (G r i) (H i j) k).
Proof.
move=> same r j k.
have small i : F0 Q (G r i).
  have [M ca] := gc r i; exists M.
  have le : Q <= Q+1 by rewrite lerDl ler01.
  exact (aer_fit_wiener_order le (le_refl _) ca).
have row := @aer_fit_frequency_row R m X A h lin ord
  (fun i => U i j) (fun i => H i j) (G r) (fun i => hc i j) small.
have high := aer_fit_integrated_frequencies (bc r j).
have eq := aer_fit_frequency_subtract lin high row.
have point : D r j = (fun x => Y r j x-(\sum_(i<m) V (G r i) (h x)*U i j x))
  by apply: funext=> x; exact (same r j x).
rewrite -point in eq.
by rewrite (aer_fit_frequency_unique unique (aer_fit_integrated_frequencies (sc r j)) eq).
Qed.

(** Source for [aer_fit_defect_weight]: blueprint eq:ce:moment.
    The actual defect is the integral of a weight evaluated
    on a single point and tangent plane. *)
Definition aer_fit_defect_weight r x :=
  (\sum_l \sum_(i<m) V (Z r l i) (h x)*D l i x) -
  (\sum_(i<m) \sum_(j<m) V (d j (G r i)) (h x)*U i j x).
Local Notation weight := aer_fit_defect_weight.

(** Source for [aer_fit_defect_modes]: blueprint eq:ce:moment.
    The two contractions commute with projection. *)
Theorem aer_fit_defect_modes r :
  (forall l i, F0 Q (Z r l i)) -> freq (weight r) (defect r).
Proof.
move=> zc.
have first l := @aer_fit_frequency_row R m X A h lin ord
  (D l) (S l) (Z r l) (sc l) (zc l).
have deriv i j : F0 Q (d j (G r i)).
  have [M ca] := gc r i; exists M; exact (aer_fit_differentiation_bound _ ca).
have second i := @aer_fit_frequency_row R m X A h lin ord
  (U i) (H i) (fun j => d j (G r i)) (hc i) (deriv i).
exact (aer_fit_frequency_subtract lin
  (@aer_fit_frequency_sum R m X A h lin J _ _ first)
  (@aer_fit_frequency_sum R m X A h lin ord _ _ second)).
Qed.

(** Source for [aer_fit_defect_bound]: blueprint eq:ce:moment.
    A first variation estimate on the weight gives the required
    negative Fourier bound without differentiating that estimate. *)
Lemma aer_fit_defect_bound r M :
  (forall l i, F0 Q (Z r l i)) ->
  0 <= M -> aer_fit_control A (weight r) M ->
  W (-Q) (defect r) ((2^+m*2)*M).
Proof.
move=> zc mp mc; exact (aer_fit_frequency_bound mp mc (aer_fit_defect_modes zc)).
Qed.
End FitProjectedModes.
