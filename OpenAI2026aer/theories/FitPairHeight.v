(** OpenAI (2026), Lemma 7.1. The difference of the two displacement functions *)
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
From Federer Require Import InnerNormInequalities.
From OpenAI2026aer Require Import FitCellScale FitPairTranslation FitHistory.
From Federer Require Import HilbertFormCompactness.
From OpenAI2026aer Require Import FitVector.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitPairHeight.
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

Variables (a b : field) (A B : R).
Variables (f g : E -> Y) (y : E) (w : Y) (s t d radius : R).
Local Notation h x := (t^-1 *: (x-y)).
Local Notation v l q z x := (l^-1 *: (z-q x)).
Hypotheses (t0 : 0 < t) (eqn : t^-1 = d*s^-1)
  (ac : S T a A) (bc : S T b B) (ar : real a) (br : real b)
  (rep1 : forall z, NO z <= radius -> f (y+t *: z) = w+t *: (vec a z : Y))
  (rep2 : forall z, NO z <= radius -> g (y+t *: z) = w+t *: (vec b z : Y)).


(** Source for [aer_fit_pair_height]: blueprint eq:ce:overlap.
    The ambient vertical coordinate cancels. In the common
    coordinates the difference is a horizontal function
    whose Fourier coefficients are known. *)
Theorem aer_fit_pair_height x (z : Y) j :
  NO (h x) <= radius ->
  V (diff b a j) (h x) = emb (d*(v s f z x) j-(v t g z x) j).
Proof.
move=> inside.
have ne := lt0r_neq0 t0.
have atx : y+t *: h x = x by rewrite scalerA (mulfV ne) scale1r addrC subrK.
have fa := @rep1 (h x) inside; have gb := @rep2 (h x) inside.
rewrite atx in fa gb.
have val : d *: v s f z x-v t g z x = (vec b (h x) : Y)-(vec a (h x) : Y).
  rewrite scalerA -eqn -scalerBr opprB [g x-z]addrC addrACA subrr add0r addrC fa gb.
  by rewrite opprD addrACA subrr add0r -scalerBr scalerA (mulVf ne) scale1r.
have coord := congr1 (fun v0 : Y => v0 j) val.
rewrite !ffunE in coord.
rewrite (aer_fit_value_subtract _ tp (bc j) (ac j))
  (@aer_fit_pair_value R m l T tp b B (h x) bc br j)
  (@aer_fit_pair_value R m l T tp a A (h x) ac ar j) -rmorphB.
congr (emb _); rewrite /vec !ffunE.
exact (esym coord).
Qed.
End FitPairHeight.
