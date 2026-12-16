(** OpenAI (2026), Lemma 7.1. Physical jets from the quadratic comparison estimate *)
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

Section FitPairJet.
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
Variables (D r t s M K : R) (j k : nat).
Local Notation b := (M*(t/s)^+j.-1).
Local Notation budget := (D* l%:R*K*(M/s^+j.-1)^+2).
Hypotheses (tp0 : 0 < t) (tr : t <= r) (rd : r <= D*t)
  (dp : 0 < D) (kn : 0 <= K) (jp : (0 < j)%N).


(** Source for [aer_fit_pair_exponent]: blueprint eq:ce:overlap.
    The displacement contributes one factor of the
    length, in addition to the squared relative height. *)
Lemma aer_fit_pair_exponent :
  D*t*(l%:R*(K*b^+2)) <= budget*r^+(2*j-1).
Proof.
have power u : (0 < u)%N -> (2*u-1)%N = (u.-1+u.-1).+1%N.
  case: u=> [|u] // _; by rewrite mul2n -addnn addSn addnS subn1.
have same : D*t*(l%:R*(K*b^+2)) = budget*t^+(2*j-1).
  by rewrite (power j jp) (exprS t) (exprD t) (exprMn j.-1 t) exprVn; ring.
have pos := mulr_ge0 (mulr_ge0 (mulr_ge0 (ltW dp) (ler0n R l)) kn)
  (sqr_ge0 (M/s^+j.-1)).
rewrite same; exact (ler_wpM2l pos (lerXn2r _ (ltW tp0) (le_trans (ltW tp0) tr) tr)).
Qed.

Variables (f : E -> Y) (a : field) (y : E) (U : set E).
Hypotheses (order : k.+2%:Z <= T)
  (inside : forall z, U z -> norm_domain_interior NO U z).

(** Source for [aer_fit_pair_jet]: blueprint eq:ce:overlap.
    Change units for all derivatives simultaneously and
    then measure the jet in the larger of the two radii. *)
Theorem aer_fit_pair_jet :
  S T a (K*b^+2) ->
  (forall z, U z -> f z = D*t *: vec a ((D*t)^-1 *: (z-y))) ->
  jet U f k r (budget*r^+(2*j-1)).
Proof.
move=> ac val.
have cap : S k.+2%:Z a (K*b^+2)
  by move=> i; exact (aer_fit_wiener_order order (le_refl _) (ac i)).
have weak := @aer_fit_vector_jet R m l k _ _ cap.
have scale := mulr_gt0 dp tp0.
have strong := @aer_fit_increment_jet R E Y NO NY gE gy setT (vec a) k 1 _
  (D*t) y U scale weak (fun _ _ => I) inside.
rewrite mulr1 in strong.
have room : 0 < r <= D*t by rewrite (lt_le_trans tp0 tr) rd.
have pos := mulr_ge0 (ltW scale) (mulr_ge0 (ler0n R l) (mulr_ge0 kn (sqr_ge0 b))).
have paid := aer_glued_jet_monotone strong room pos aer_fit_pair_exponent.
exact (aer_glued_jet_eq paid (fun z hz => esym (val z hz))).
Qed.
End FitPairJet.
