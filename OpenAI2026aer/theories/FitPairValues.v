(** OpenAI (2026), Lemma 7.1. Values of the regularised difference *)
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
From Federer Require Import InnerNormInequalities HilbertFormCompactness.
From OpenAI2026aer Require Import FitCellScale FitPairTranslation FitHistory.
From OpenAI2026aer Require Import FitTranslate FitVector FitConcentric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitPairValues.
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
Variable T : int.
Hypothesis tp : 0 <= T.
Local Notation cst := (@aer_fit_constant R m).
Local Notation law := (ComplexScalars.laws R).

Variables (a b h0 : field) (A B H : R) (n : nat) (r u K : R) (z0 : coeff).
Hypotheses (bound : T <= n%:Z)
  (band : @aer_fit_band R m n r u z0 K)
  (ac : S T a A) (bc : S T b B) (hc : S T h0 H)
  (same : forall i, mul z0 (h0 i) = mul z0 (diff a b i)).

(** Source for [aer_fit_pair_values]: blueprint eq:ce:overlap.
    The localised identity holds on the whole plateau.
    Taking real parts then gives the difference in the
    normal coordinates. *)
Lemma aer_fit_pair_values z :
  NO z <= r -> vec h0 z = vec a z-vec b z.
Proof.
move=> inside; apply/ffunP=> i.
have zc := aer_fit_wiener_order bound (le_refl _) (aer_fit_band_bound band).
have test := aer_fit_value_multiply z tp zc (hc i).
rewrite (same i) (aer_fit_value_multiply z tp zc
  (aer_fit_wiener_subtract (ac i) (bc i))) (aer_fit_band_one band inside)
  !mul1r (aer_fit_value_subtract z tp (ac i) (bc i)) in test.
by rewrite /vec !ffunE -test (complex_re_add law) re_neg.
Qed.

Variables (f g : E -> Y) (y : E) (w : Y) (t v : R).
Hypotheses (t0 : 0 < t) (rv : r <= v)
  (rep1 : forall z, NO z <= v -> f (y+t *: z) = w+t *: vec a z)
  (rep2 : forall z, NO z <= v -> g (y+t *: z) = w+t *: vec b z).

(** Source for [aer_fit_pair_physical]: blueprint eq:ce:overlap.
    The change back to the original graph cancels the
    common vertical translation. *)
Theorem aer_fit_pair_physical x :
  NO (t^-1 *: (x-y)) <= r -> f x-g x = t *: vec h0 (t^-1 *: (x-y)).
Proof.
move=> inside; have ok := le_trans inside rv.
have id0 : y+t *: (t^-1 *: (x-y)) = x
  by rewrite scalerA (mulfV (lt0r_neq0 t0)) scale1r addrC subrK.
have fa := @rep1 _ ok; have gb := @rep2 _ ok.
rewrite id0 in fa gb.
by rewrite fa gb (@aer_fit_pair_values _ inside) (scalerBr t) opprD addrACA subrr add0r.
Qed.
End FitPairValues.
