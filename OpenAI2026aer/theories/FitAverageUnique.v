(** OpenAI (2026), Lemma 7.1. Uniqueness for continuous functions in the period cube *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitCircleWeight FitGrid.
From Federer Require Import GrassmannAbbreviations RealTrigonometryUP
  CircularTrigonometryUP CircularTrigonometrySealed.
From OpenAI2026aer Require Import FitPhase FitSumExistence FitSum FitSynthesis
  FitTensor FitProductLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.
From OpenAI2026aer Require Import FitCharacter FitFejer FitSamples FitRecovery FitRefinement FitMesh FitAverage FitAction FitAverageAction FitAverageSeries FitAverageTest FitAverageWeight FitValueSum FitPatches FitAlgebra FitEvaluation FitConjugate.

Section FitAverageUnique.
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

Local Notation G := (@aer_fit_grid m).
Local Notation W := (@aer_fit_wiener R m).
Local Notation W1 := (@aer_fit_circle_weight R).
Local Notation E := (R_n R m).
Local Notation P := (@aer_fit_phase R).
Local Notation complete := (@complex_scalar_norm_complete R).
Local Notation abs := (@aer_fit_absolute R _ CR N).
Local Notation sum := (@aer_fit_sum R _ CR N).
Local Notation mode := (fun (k : int) (x : R) => P (k%:~R*x)).
Local Notation circle a := (@aer_fit_synthesis R _ R a mode).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation phase := (@aer_fit_character R m).
Local Notation sample := (@aer_fit_sample R).
Local Notation F0 n := {ffun 'I_m -> 'I_n}.

Local Notation len := (pi+pi).
Local Notation node := (@aer_fit_node R m).
Local Notation cube := (@aer_fit_cube R m).
Local Notation trig := (@CircularTrigonometry.laws R).
Local Notation basic := (circular_trig_basic trig).
Local Notation pp := (real_trigonometry_pi_positive basic).

Local Notation refine := (@aer_fit_refine m).
Local Notation mass n := ((n%:R:C)^+m).
Local Notation vol n := ((n%:R:R)^+m).
Local Notation avg := (@aer_fit_mesh R m).
Local Notation limit := (@aer_fit_average R m).
Local Notation V := (@aer_fit_function R m).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation star := (@aer_fit_conjugate R m).


(** Source for [aer_fit_zero_moments]: blueprint eq:ce:inverse.
    A nonnegative cutoff of positive mean tests the oscillation
    on a small box. If all the moments vanish, this oscillation
    bounds the modulus of the value at the centre. *)
Theorem aer_fit_zero_moments f M x :
  cube x -> 0 <= M -> (forall y, cube y -> N (f y) <= M) ->
  (forall k, limit (fun y => f y*phase k y) 0) ->
  (forall e, 0 < e -> exists d, 0 < d /\ forall y, cube y ->
    (forall i, `|y i-x i| <= d) -> N (f x-f y) <= e) ->
  f x = 0.
Proof.
move=> cx mp bd moments cont.
case: (eqVneq (f x) 0)=> // live.
have ep := complex_modulus_gt0 live.
pose e := N (f x)/2.
have pe : 0 < e by rewrite /e; lra.
have [d [dp near]] := cont e pe.
have [a [A [ac ap mean pos off]]] := aer_fit_interior_weight cx dp.
have orth := aer_fit_average_test (le_refl _) ac mp bd moments.
have [_ _ scale] := (@aer_fit_average_linear R m).
have shift := aer_fit_action_subtract (@aer_fit_average_linear R m)
  (scale (f x) _ _ mean) orth.
have le : N (f x*a 0-0) <= e*N (a 0).
  apply: (aer_fit_average_weight shift mean (ltW pe) pos)=> y cy.
  rewrite -mulrBl complex_modulus_mul.
  case: (eqVneq (V a y) 0)=> [eqn|ne].
  - by rewrite eqn (real_seminorm_zero gn.1) !mulr0.
  exact (ler_wpM2r (complex_modulus_ge0 _) (near _ cy (off _ cy ne))).
rewrite subr0 complex_modulus_mul (ler_pM2r ap) /e in le.
exfalso; by lra.
Qed.

(** Source for [aer_fit_average_reconstruction]: blueprint eq:ce:inverse.
    A continuous function with absolutely summable coefficients
    agrees with their Fourier series at every interior point
    where the series is continuous. *)
Theorem aer_fit_average_reconstruction f M a t A x :
  cube x -> 0 <= M -> (forall y, cube y -> N (f y) <= M) ->
  0 <= t -> W t a A ->
  (forall k, limit (fun y => f y*phase (-k) y) (a k)) ->
  (forall e, 0 < e -> exists d, 0 < d /\ forall y, cube y ->
    (forall i, `|y i-x i| <= d) ->
    N (f x-f y)+N (V a x-V a y) <= e) ->
  V a x = f x.
Proof.
move=> cx mp bd tp ac moments cont.
have ap := aer_fit_wiener_nonnegative ac.
pose g y := f y-V a y.
have sup y (cy : cube y) : N (g y) <= M+A.
  apply: le_trans (real_seminorm_triangle gn.1 _ _) _.
  rewrite (real_seminorm_negate gn.1).
  exact (lerD (bd _ cy) (aer_fit_function_bound y tp ac)).
have zero k : limit (fun y => g y*phase k y) 0.
  have hit := aer_fit_action_subtract (@aer_fit_average_linear R m)
    (moments (-k)) (aer_fit_average_series (-k) tp ac).
  have same : (fun y => g y*phase k y) =
      (fun y => f y*phase (- -k) y - V a y*phase (- -k) y).
    by apply: funext=> y; rewrite opprK /g mulrBl.
  by rewrite same; rewrite subrr in hit.
suff h : g x = 0 by apply/esym/eqP; rewrite -subr_eq0; exact/eqP.
apply: (aer_fit_zero_moments cx (addr_ge0 mp ap) sup zero)=> e ep.
have [d [dp near]] := cont _ ep.
exists d; split=> // y cy close.
have eqn : g x-g y = (f x-f y) + -(V a x-V a y) by rewrite /g; ring.
rewrite eqn; apply: le_trans (real_seminorm_triangle gn.1 _ _) _.
by rewrite (real_seminorm_negate gn.1); exact (near _ cy close).
Qed.
End FitAverageUnique.
