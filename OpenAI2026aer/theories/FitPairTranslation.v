(** OpenAI (2026), Lemma 7.1. Translation of the base and of the vertical origin *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase FitPhaseRemainder FitLaplacian FitIncrement FitDirectional
  FitIteration FitEvaluation FitSmooth FitJetBound GluedJet GluedJetSum
  FitConjugate FitStar FitRealPart FitValueSum.
From Federer Require Import FiniteCoordinates ComplexScalarCoordinateBounds Hom NormDifferentialUP
  NormDifferentialLocal NormClassOneUP NormRegularity NormPartialDerivative
  CoordinateClassSuccessor NormDifferentialFiniteCalculus NormClassHigherFields.
From Federer Require Import EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric.
From Federer Require Import GrassmannAbbreviations.
From OpenAI2026aer Require Import FitIdentity FitMonomial FitResolvent FitProjectionComplex.
From Federer Require Import HilbertFormCompactness.
From OpenAI2026aer Require Import FitVector.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitPairTranslation.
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
Local Notation star := (@aer_fit_conjugate R m).
Local Notation Re := (@aer_fit_real_part R m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation real := (fun a : field => forall i, star (a i) = a i).
Local Notation plus a b := (fun i k => a i k+b i k).
Variable T : int.
Hypothesis tp : 0 <= T.
Local Notation cst := (@aer_fit_constant R m).
Local Notation law := (ComplexScalars.laws R).


(** Source for [aer_fit_pair_translation]: blueprint eq:ce:overlap.
    Translating the base multiplies each coefficient by
    a unit scalar. Only the constant mode is changed by
    the shift of the vertical origin. *)
Theorem aer_fit_pair_translation (a : field) (x : E) (v : Y) A B :
  S T a A -> real a -> NY v <= B ->
  exists b, [ /\ S T b (A+B), real b &
    forall z, vec b z = (vec a (x+z) : Y)+v ].
Proof.
move=> ac ar vb.
pose b (j : 'I_l) k := a j k*P k x+cst (emb (v j)) k.
have cc j : W T (cst (emb (v j))) B.
  have test := @aer_fit_constant_bound R m (emb (v j)) T.
  rewrite complex_modulus_real in test.
  exact (aer_fit_wiener_order (le_refl _) (le_trans
    (@euclidean_coordinate_norm_bound R l j v) vb) test).
have bc : S T b (A+B)
  by move=> j; exact (aer_fit_wiener_add (aer_fit_translate_bound x (ac j)) (cc j)).
have val j z : V (b j) z = V (a j) (x+z)+emb (v j).
  by rewrite /b (aer_fit_value_add z tp (aer_fit_translate_bound x (ac j)) (cc j))
    (aer_fit_value_translate x z tp (ac j)) aer_fit_value_constant.
exists b; split=> //.
- move=> j; apply/(aer_fit_real_identity tp (bc j)).2=> z _.
  by rewrite val conjugate_add conjugate_real -(aer_fit_conjugate_value _ tp (ac j)) (ar j).
move=> z; apply/ffunP=> j; rewrite /vec !ffunE.
by rewrite val (complex_re_add law) re_embed.
Qed.

(** Source for [aer_fit_pair_value]: blueprint eq:ce:overlap.
    On a real graph the scalar mode of each component
    evaluates to the embedded real coordinate. *)
Lemma aer_fit_pair_value a A z :
  S T a A -> real a -> forall j, V (a j) z = emb (vec a z j).
Proof.
move=> ac ar j; rewrite /vec ffunE; symmetry.
apply: aer_fit_fixed_scalar.
by rewrite -(aer_fit_conjugate_value _ tp (ac j)) (ar j).
Qed.
End FitPairTranslation.
