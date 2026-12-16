(** OpenAI (2026), Lemma 7.1. The dual test bound for the projected first moment *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitSynthesis FitCharacter FitLattice FitAction FitLaplacian FitPhase.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitTestAction.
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
Variable X : Type.
Variable A : (X -> C) -> C -> Prop.
Variable h : X -> E.
Hypothesis lin : aer_fit_linear_action A.
Local Notation control := (@aer_fit_control R X A).
Local Notation act := (@aer_fit_frequencies R m X A h).


(** Source for [aer_fit_action_value]: blueprint eq:ce:moment.
    Testing by an absolutely convergent series evaluates
    the constant mode of the product. *)
Lemma aer_fit_action_value q a b M B y :
  0 <= M -> control q M -> act q a -> W Q b B ->
  A (fun x => V b (h x)*q x) y -> mul b a 0 = y.
Proof.
move=> mp bound freq bc test.
apply: (@aer_fit_action_multiply R m X A h lin q a b M B 0 y mp bound freq bc).
have eqn : (fun x => V b (h x)*(q x*P (-0) (h x))) =
    (fun x => V b (h x)*q x).
  apply: funext=> x; rewrite oppr0 /P big1 ?aer_fit_phase_zero ?mulr1 //.
  by move=> i _; rewrite ffunE mul0r.
by rewrite eqn.
Qed.

(** Source for [aer_fit_action_estimate]: blueprint eq:ce:moment.
    The control on the integral is used only for identifying
    its value. The estimate itself uses the smaller negative
    norm of the coefficients. *)
Theorem aer_fit_action_estimate q a b M B s t D y :
  0 <= M -> control q M -> act q a ->
  Q <= t -> `|s| <= t -> W t b B -> W s a D ->
  A (fun x => V b (h x)*q x) y -> N y <= B*D.
Proof.
move=> mp bound freq low high bc ac test.
have b1 := aer_fit_wiener_order low (le_refl _) bc.
have b2 := aer_fit_wiener_order high (le_refl _) bc.
have same := aer_fit_action_value mp bound freq b1 test.
have le := aer_fit_wiener_coefficient 0 (aer_fit_multiply_bound b2 ac).
by rewrite aer_fit_weight_constant divr1 same in le.
Qed.

(** Source for [aer_fit_action_real]: blueprint eq:ce:moment.
    A real test agrees with its series throughout the open cube.
    Outside the cube the weight must vanish. *)
Theorem aer_fit_action_real (f : E -> R) q a b M B s t D y :
  0 <= M -> control q M -> act q a ->
  Q <= t -> `|s| <= t -> W t b B -> W s a D ->
  (forall z, aer_fit_cube z -> V b z = emb (f z)) ->
  (forall x, q x != 0 -> aer_fit_cube (h x)) ->
  A (fun x => emb (f (h x))*q x) y -> N y <= B*D.
Proof.
move=> mp bound freq low high bc ac val support test.
apply: (aer_fit_action_estimate mp bound freq low high bc ac).
have eqn : (fun x => V b (h x)*q x) = (fun x => emb (f (h x))*q x).
  apply: funext=> x; case: (eqVneq (q x) 0)=> [eqn|ne].
  - by rewrite eqn !mulr0.
  by rewrite (val _ (support x ne)).
by rewrite eqn.
Qed.
End FitTestAction.
