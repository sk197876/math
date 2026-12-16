(** OpenAI (2026), Lemma 7.1. The jet on the physical overlap *)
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
From OpenAI2026aer Require Import FitPairJet FitPairValues FitMomentGeometry FitOrders FitCutoffs.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitPairRescale.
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

Variables (D r t s M K : R) (j k : nat).
Local Notation T := (j%:Z+2).
Local Notation n := (@aer_fit_cutoff_order m j).
Local Notation rho := (D^-1).
Local Notation rad i := ((i : nat)%:R*rho).
Local Notation b := (M*(t/s)^+j.-1).
Local Notation budget := (D* l%:R*K*(M/s^+j.-1)^+2).
Variables (cuts : nat -> coeff) (bump : coeff) (B : R)
  (f g : E -> Y) (a e : field) (alpha : R) (x y : E) (w : Y) (U : set E).
Hypotheses (tp : 0 < t) (lo : t <= r) (hi : r <= 2*t) (near : NO (x-y) <= r)
  (dp : 0 < D) (large : 2 <= D) (kn : 0 <= K) (jp : (0 < j)%N)
  (order : (m+4 <= j)%N) (high : (k <= j)%N)
  (family : @aer_fit_cutoffs R m n rho cuts bump B)
  (ac : S T a alpha) (ec : S T e alpha)
  (rep1 : forall z, NO z <= rad 80%N -> f (y+(D*t) *: z) = w+(D*t) *: vec a z)
  (rep2 : forall z, NO z <= rad 80%N -> g (y+(D*t) *: z) = w+(D*t) *: vec e z)
  (inside : forall z, U z -> norm_domain_interior NO U z)
  (ball : forall z, U z -> NO (z-x) <= r).


(** Source for [aer_fit_pair_rescale]: blueprint eq:ce:overlap.
    The whole overlap lies on the plateau of the last
    cutoff. The rescaled jet has order twice the decay
    exponent less one in the physical radius. *)
Theorem aer_fit_pair_rescale h :
  S T h (K*b^+2) ->
  (forall i, mul (cuts 16%N) (h i) = mul (cuts 16%N) (diff e a i)) ->
  jet U (fun z => g z-f z) k r (budget*r^+(2*j-1)).
Proof.
move=> hc same.
have tp0 : 0 <= T by rewrite addr_ge0.
have bound := le_trans hi (ler_wpM2r (ltW tp) large).
have kj : k.+2%:Z <= T by rewrite -PoszD lez_nat addn2.
apply: (@aer_fit_pair_jet R m l T D r t s M K j k tp lo bound dp kn jp
  (fun z => g z-f z) h y U kj inside hc)=> z uz.
have [_ _ _ _ [_ cap]] := @aer_fit_orders m j order.
have ck := @aer_fit_cutoff_band R m n rho cuts bump B family 16%N isT.
have rp : 0 < rho by rewrite invr_gt0.
have le : rad 16%N <= rad 80%N by rewrite ler_pM2r // ler_nat.
apply: (@aer_fit_pair_physical R m l T tp0 e a h alpha alpha _ n _ _ B _ cap ck
  ec ac hc same g f y w (D*t) (rad 80%N) (mulr_gt0 dp tp) le rep2 rep1 z).
rewrite (@aer_fit_cell_radius R m D t y dp tp).
have cap0 := @aer_fit_pair_cell R m x y r t hi near z (@ball z uz).
apply: le_trans cap0 _.
by rewrite ler_pM2r // ler_nat.
Qed.
End FitPairRescale.
