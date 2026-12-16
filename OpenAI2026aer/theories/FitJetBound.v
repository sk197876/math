(** OpenAI (2026), Lemma 7.1. Bounds for all derivatives of a Fourier expansion *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase FitPhaseRemainder FitLaplacian FitIncrement FitDirectional.
From Federer Require Import FiniteCoordinates ComplexScalarCoordinateBounds Hom NormDifferentialUP
  NormDifferentialLocal NormClassOneUP NormRegularity NormPartialDerivative
  CoordinateClassSuccessor NormClassHigherFields NormHigherDifferentialUP
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearZero
  MultilinearSuccessorArguments.
From OpenAI2026aer Require Import FitSmooth GluedJet GluedJetEvaluation.
From Federer Require Import EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric.
From Federer Require Import GrassmannAbbreviations HilbertFormCompactness NormDifferentialDirectional.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitJetBound.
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
Variables (Y : lmodType R) (NY : Y -> R).
Hypothesis gy : is_real_norm NY.
Variable v : Y.
Hypothesis unit : NY v <= 1.
Local Notation Z := (fun j => @ContinuousMultilinear.space R j E Y NO NY gE gy).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j E Y NO NY gE gy).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j E Y NO NY gE gy).
Local Notation laws := (fun j => @ContinuousMultilinear.laws R j E Y NO NY gE gy).
Local Notation HD := (@has_norm_higher_differential R E Y NO Z ev ZN).
Local Notation f := (@aer_fit_real_field R m Y v).
Local Notation jet := (@aer_glued_jet R E Y NO NY gE gy).

(** Source for [aer_fit_jet_series]: blueprint eq:ce:inverse.
    Differentiation in fixed directions produces another series.
    Its bound contains the product of the lengths of those directions. *)
Lemma aer_fit_jet_series i k a A :
  (i <= k)%N -> W k.+2%:Z a A -> forall u : {ffun 'I_i -> E},
  exists b, W ((k-i)%N).+2%:Z b (A*(\prod_(j<i) NO (u j))) /\
    forall x z, HD setT (f a) i x z -> ev i u z = f b x.
Proof.
move=> ik ac.
have cf := @aer_fit_real_smooth R m Y NY gy v unit k a A ac.
have [G [dg _]] := @norm_class_higher_fields R E Y NO NY gE gy Z ev ZN laws
  setT (f a) k cf.
elim: i ik=> [|i ih] ik u.
- exists a; split; first by rewrite subn0 big_ord0 mulr1.
  move=> x z dz; rewrite (zero_arity_arguments_unique u [ffun _ : 'I_0 => (0:E)]).
  exact dz.2.
have [w [h ->]] := multilinear_successor_arguments_surjective u.
have low := leq_trans (leqnSn i) ik.
have [b [bc value]] := ih low w.
have next : (k-i = (k-i.+1).+1)%N by rewrite subnSK.
have eqn : ((k-i)%N).+2%:Z = ((k-i.+1)%N).+2%:Z+1 by rewrite next addrC.
have bc' := bc; rewrite eqn in bc'.
have out := aer_fit_directional_bound h bc'.
rewrite mulrC -mulrA in out.
exists (D h b); split.
- by rewrite aer_glued_arguments_product.
move=> x z dz.
have [L [dl eval]] := @aer_glued_evaluation_differential R E Y NO NY gE gy
  setT (f a) i (G i) z x w (dg _ low) dz.
have low2 : (2:int) <= ((k-i)%N).+2%:Z by [].
have small := aer_fit_wiener_order low2 (le_refl _) bc.
have [H [dh val]] := @aer_fit_real_differential R m Y NY gy v unit b _ x small.
have same y (ay : setT y) := value y _ (dg _ low y ay).
have id := norm_differential_unique gE gy
  (norm_differential_domain_agreement gE same dl) dh.
by rewrite -(eval h) id (val h).
Qed.

(** Source for [aer_fit_jet_bound]: blueprint eq:ce:inverse.
    Take the least homogeneous bound for the multilinear norm. *)
Theorem aer_fit_jet_bound k a A :
  W k.+2%:Z a A -> jet setT (f a) k 1 A.
Proof.
move=> ac.
split; first exact (@aer_fit_real_smooth R m Y NY gy v unit k a A ac).
move=> i ik x _ z dz.
rewrite expr1n divr1.
apply: (multilinear_operator_least (continuous_multilinear_norm_laws (laws i) z)
  (aer_fit_wiener_nonnegative ac))=> u.
have [b [bc value]] := aer_fit_jet_series ik ac u.
rewrite (value _ _ dz).
have low : (0:int) <= ((k-i)%N).+2%:Z by [].
exact (le_trans (@aer_fit_real_bound R Y NY gy v unit _) (aer_fit_function_bound x low bc)).
Qed.
End FitJetBound.
