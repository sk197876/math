(** OpenAI (2026), Lemma 7.1. Uniform control along the dyadic sequence *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase FitPhaseRemainder FitLaplacian FitIncrement FitDirectional
  FitIteration FitEvaluation FitSmooth FitJetBound GluedJet GluedJetSum
  FitConjugate FitStar FitRealPart FitValueSum FitVector FitHistory.
From Federer Require Import FiniteCoordinates ComplexScalarCoordinateBounds Hom NormDifferentialUP
  NormDifferentialLocal NormClassOneUP NormRegularity NormPartialDerivative
  CoordinateClassSuccessor NormDifferentialFiniteCalculus NormClassHigherFields.
From Federer Require Import EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric HilbertFormCompactness.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitAccumulation.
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
Local Notation re := (@ComplexScalars.re R).
Local Notation law := (ComplexScalars.laws R).
Local Notation gE := (inner_norm_real_norm ip).
Local Notation D := (@aer_fit_directional R m).
Variable l : nat.
Local Notation Y := (R_n R l).
Local Notation NY := (inner_norm (@euclidean_inner_productP R l)).
Local Notation gy := (inner_norm_real_norm (@euclidean_inner_productP R l)).
Local Notation field := ('I_l -> coeff).
Local Notation S := (@aer_fit_system R m 'I_l).
Local Notation diff a b := (fun j k => a j k-b j k).
Local Notation basis := (@coordinate_basis R m).
Local Notation e := (@coordinate_basis R l).
Local Notation term a i := (@aer_fit_real_field R m Y (e i) (a i)).
Local Notation jet := (@aer_glued_jet R E Y NO NY gE gy).

Local Notation vec := (fun a z => (@aer_fit_vector R m l a z : Y)).
Local Notation star := (@aer_fit_conjugate R m).
Local Notation Re := (@aer_fit_real_part R m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation real := (fun a : field => forall i, star (a i) = a i).
Local Notation plus a b := (fun i k => a i k+b i k).
Variables (T : int) (p : R).
Local Notation ctl := (@aer_fit_scale_control R m l T p).
Variables K B M : R.
Local Notation rate n := (M/(2^+n)).


(** Source for [aer_fit_accumulated]: blueprint ce:fit.
    Accumulate an upper bound for the norms of the successive
    corrections using the dyadic geometric series. *)
Definition aer_fit_accumulated n := K*B*(2*(M-rate n)).
Local Notation cost := aer_fit_accumulated.

(** Source for [aer_fit_accumulated_step]: blueprint ce:fit.
    The increment pays the cost of the new correction at
    every subsequent scale. *)
Lemma aer_fit_accumulated_step n : cost n.+1 = cost n+K*(B*rate n).
Proof.
have eqn : rate n.+1+rate n.+1 = rate n.
  rewrite exprSr invfM !mulrA.
  exact (esym (splitr (rate n))).
rewrite /cost; change (K*B*(2*(M-rate n.+1)) = K*B*(2*(M-rate n))+K*(B*rate n)).
rewrite -eqn.
by ring.
Qed.

Hypotheses (tp : 0 <= T) (kp : 0 <= K) (bp : 0 <= B) (mp : 0 <= M).

(** Source for [aer_fit_accumulated_bound]: blueprint ce:fit.
    The budget stays bounded by a fixed multiple of the
    initial height tolerance. *)
Lemma aer_fit_accumulated_bound n : cost n <= 2*K*B*M.
Proof.
have pos : 0 <= rate n by rewrite divr_ge0 // exprn_ge0.
have eqn : 2*K*B*M = K*B*(2*M) by ring.
have le : M-rate n <= M by lra.
rewrite /cost eqn; exact (ler_wpM2l (mulr_ge0 kp bp) (ler_wpM2l (ler0n _ _) le)).
Qed.

(** Source for [aer_fit_accumulated_initial]: blueprint ce:fit.
    Begin the sequence with the horizontal plane. *)
Lemma aer_fit_accumulated_initial x t :
  ctl x t (fun _ => 0) (cost 0%N).
Proof.
rewrite /cost expr0 divr1 subrr !mulr0.
exact (@aer_fit_scale_zero R m l T p x t).
Qed.

(** Source for [aer_fit_accumulated_advance]: blueprint ce:fit.
    Add the new graph in the coordinates of the present
    fitting scale. The full norm of the earlier graph
    incurs no further extension cost. *)
Theorem aer_fit_accumulated_advance n x t u f a A :
  @aer_fit_scale_supply R m T p K ->
  0 < t -> u <= t -> ctl x t f (cost n) ->
  S T a A -> A <= B*rate n ->
  ctl x u (fun y => f y+t *: vec a (t^-1 *: (y-x))) (cost n.+1).
Proof.
move=> avail pos low fc ac cap.
have wide : S T a (B*rate n).
  move=> i; exact (aer_fit_wiener_order (le_refl _) cap (ac i)).
have delta := @aer_fit_scale_increment R m l T p tp x t a _ K avail pos wide.
have next := @aer_fit_scale_add R m l T p tp x t _ _ _ _ fc delta.
rewrite aer_fit_accumulated_step.
move=> s sp su; exact (next _ sp (le_trans su low)).
Qed.
End FitAccumulation.
