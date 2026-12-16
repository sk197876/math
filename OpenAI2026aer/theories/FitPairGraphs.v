(** OpenAI (2026), Lemma 7.1. Representing both fits in one periodic box *)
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
From OpenAI2026aer Require Import FitPairRepresentatives FitPairIntercept.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitPairGraphs.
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
Variables (D r t p : R) (x y : E).
Local Notation rho := (D^-1).
Local Notation rad i := (((i:nat)%:R:R)*rho).
Local Notation s := (D*t).
Local Notation shift := (s^-1 *: (y-x)).
Local Notation ctl := (@aer_fit_scale_control R m l T p).
Hypotheses (dp : 0 < D) (t0 : 0 < t) (lo : t <= r) (hi : r <= 2*t)
  (near : NO (x-y) <= r) (room : rad 128%N < p).

Variables (f g : E -> Y) (A B H alpha : R).
Local Notation lip h := (forall u v, NY (h u-h v) <= A*NO (u-v)).
Local Notation common h a :=
  (forall z, NO z <= rad 80%N -> h (y+s *: z) = g y+s *: (vec a z : Y)).
Hypotheses (ap : 0 <= A) (bp : 0 <= B) (large : 1 <= D)
  (small : H+(5*A+3*B) <= alpha) (lf : lip f) (lg : lip g)
  (cf : ctl x (D*r) f H) (cg : ctl y (D*t) g H).


(** Source for [aer_fit_pair_graphs]: blueprint eq:ce:overlap.
    The second fit supplies the common vertical origin.
    A point of the support in its central ball controls
    the vertical translation for the first fit. *)
Theorem aer_fit_pair_graphs z w :
  NO (z-y) <= t -> NY (w-f z) <= B*r -> NY (w-g z) <= B*t ->
  exists a e, [ /\ S T a alpha, S T e alpha, real a, real e & common f a /\ common g e ].
Proof.
move=> center fa ga.
have intercept := @aer_fit_pair_intercept R m x y r t t0 hi near l f g A B D z w
  ap bp large (lf x z) (lg y z) center fa ga.
have [a [ac ar rep1]] := @aer_fit_pair_representatives R m l T tp D r t p x y (g y)
  dp t0 lo hi near room f H (5*A+3*B) cf intercept.
have [e [ec er rep2]] := @cg _ (mulr_gt0 dp t0) (le_refl _).
have le : H <= alpha.
  apply: le_trans _ small; by rewrite lerDl addr_ge0 ?mulr_ge0 ?ler0n.
exists a,e; split=> //.
- by move=> i; exact (aer_fit_wiener_order (le_refl _) small (ac i)).
- by move=> i; exact (aer_fit_wiener_order (le_refl _) le (ec i)).
split=> // u hu; apply: rep2.
apply: le_trans hu _; apply: le_trans _ (ltW room).
by rewrite ler_pM2r ?invr_gt0 // ler_nat.
Qed.
End FitPairGraphs.
