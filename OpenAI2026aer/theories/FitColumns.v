(** OpenAI (2026), Lemma 7.1. Coordinate formulae for the first two graph derivatives *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase FitPhaseRemainder FitLaplacian FitIncrement FitDirectional
  FitIteration FitEvaluation FitSmooth FitJetBound GluedJet GluedJetSum FitVector OperatorCalculus.
From Federer Require Import FiniteCoordinates ComplexScalarCoordinateBounds Hom NormDifferentialUP
  NormDifferentialLocal NormClassOneUP NormRegularity NormPartialDerivative
  CoordinateClassSuccessor NormDifferentialFiniteCalculus NormClassHigherFields NormOperatorNormUP ContinuousOperatorUP.
From Federer Require Import EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric.
From Federer Require Import GrassmannAbbreviations HilbertFormCompactness NormDifferentialDirectional.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitColumns.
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
Local Notation vec := (@aer_fit_vector R m l).
Local Notation H := (Hom E Y).
Variable ON : H -> R.
Hypothesis go : is_real_norm ON.
Hypothesis op : forall T, is_norm_operator_norm NO NY T (ON T).
Variable U : set E.

(** Source for [aer_fit_vector_slope]: blueprint ce:fit.
    An arbitrary differential on an open subpatch agrees
    with the Fourier formula at every point of that patch. *)
Lemma aer_fit_vector_slope f A x F0 :
  S 2 f A -> has_norm_differential NO NY U (vec f) x F0 ->
  forall i, F0 (basis i) = vec (fun j => d i (f j)) x.
Proof.
move=> fc exact0.
have [F [df eqn]] := aer_fit_vector_column x fc.
have dg := norm_differential_restrict (@subsetT _ U)
  (norm_differential_interior exact0) df.
by rewrite (norm_differential_unique gE gy exact0 dg).
Qed.

(** Source for [aer_fit_vector_hessian]: blueprint ce:fit.
    Evaluate the derivative of the first differential on a
    fixed vector and use the column formula once more. *)
Theorem aer_fit_vector_hessian f A (F0 : E -> H) x M0 :
  S 3 f A ->
  (forall z, U z -> has_norm_differential NO NY U (vec f) z (F0 z)) ->
  has_norm_differential NO ON U F0 x M0 ->
  forall i h, M0 (basis i) (basis h) = vec (fun j => d i (d h (f j))) x.
Proof.
move=> fc df dm i h.
have [G [dg value]] := @aer_fixed_differential R E Y NO NY gE gy ON go op
  E NO gE U F0 x M0 (basis h) dm.
have low : (2:int) <= 3 by [].
have bound : S 2 f A
  by move=> j; exact (aer_fit_wiener_order low (le_refl _) (fc j)).
have one z (uz : U z) := aer_fit_vector_slope bound (@df z uz) h.
have hit := norm_differential_domain_agreement gE one dg.
have col : S 2 (fun j => d h (f j)) A.
  move=> j.
  have bd : W (2+1) (f j) A by rewrite (ltac:(by []) : (2:int)+1 = 3); exact (fc j).
  exact (aer_fit_differentiation_bound _ bd).
by rewrite -(value (basis i)); exact (aer_fit_vector_slope col hit i).
Qed.
End FitColumns.
