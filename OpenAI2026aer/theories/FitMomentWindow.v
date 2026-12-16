(** OpenAI (2026), Lemma 7.1. A common plateau for the two projected moments *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitEvaluation
  FitAlgebraLaws FitConjugate FitPatches FitBall FitIdentity FitBump FitConcentric FitCutoffs FitLaplacian FitLeibniz.
From Federer Require Import GrassmannAbbreviations CircularTrigonometryUP
  CircularTrigonometrySealed EuclideanCoordinateMetric EuclideanInnerProduct
  InnerMetric InnerNorm InnerNormInequalities MetricClosedBalls FiniteSeparatedMetricNetUP
  EuclideanClosedBallCompact UniformEllipticCoefficients.
From Federer Require Import Hom.
From OpenAI2026aer Require Import FitRelations FitRingSquare.
From OpenAI2026aer Require Import FitCellScale FitMomentGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitMomentWindow.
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
Local Notation cube := (@aer_fit_cube R m).
Local Notation star := (@aer_fit_conjugate R m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation pi := (@CircularTrigonometry.half_period R).

Local Notation ip := (@euclidean_inner_productP R m).
Local Notation norm := (inner_norm ip).
Variables (x y : E) (r t D : R) (n : nat).
Hypotheses (tp : 0 < t) (lo : t <= r) (hi : r <= 2*t) (near : norm (x-y) <= r)
  (dp : 0 < D).
Local Notation rho := (D^-1).
Local Notation rad i := (((i:nat)%:R:R)*rho).
Hypothesis room : 4*(rad 128%N) < pi.
Variables (cuts : nat -> coeff) (b : coeff) (B : R).
Hypothesis family : @aer_fit_cutoffs R m n rho cuts b B.
Variables (chi c : E -> R) (dc : E -> Hom E R^o) (K : R).
Hypothesis wt : @aer_fit_ring_test R m rho chi c dc K.
Local Notation z := (cuts 88%N).
Local Notation h a := ((D*r)^-1 *: (a-x)).
Local Notation g a := ((D*t)^-1 *: (a-y)).


(** Source for [aer_fit_pair_cube]: blueprint eq:ce:overlap.
    The second periodic coordinate is still in the open
    period cube over the larger support. Hence no translated
    copy of the test contributes to the integral. *)
Lemma aer_fit_pair_cube a :
  norm (a-x) <= 120*r \/ norm (a-y) <= 120*t -> cube (g a).
Proof.
move=> hit i.
have low : norm (g a) <= 242*rho.
  rewrite (@aer_fit_cell_radius R m D t y dp tp).
  exact (@aer_fit_pair_region R m x y r t tp hi near a hit).
have pos : 0 < rho by rewrite invr_gt0.
have wide : 242*rho <= 4*(rad 128%N)
  by rewrite mulrA ler_pM2r // -natrM ler_nat.
exact (le_lt_trans (@euclidean_coordinate_norm_bound R m i _) (le_lt_trans low
  (le_lt_trans wide room))).
Qed.

(** Source for [aer_fit_pair_plateau]: blueprint eq:ce:overlap.
    On the support of an inner test with index below
    sixty both moment cutoffs and the smaller mass cutoff
    are one. *)
Theorem aer_fit_pair_plateau i a :
  (i < 60)%N ->
  (norm (a-x) <= 120*r \/ norm (a-y) <= 120*t) ->
  V (cuts i) (g a) != 0 ->
  [ /\ norm (a-x) <= 120*r, norm (a-y) <= 120*t,
    V z (h a) = 1, V z (g a) = 1 &
    c (g a) = 1 /\ norm (g a) < 60*rho ].
Proof.
move=> low hit ne.
have pos : 0 < rho by rewrite invr_gt0.
have rp := lt_le_trans tp lo.
have cube0 := @aer_fit_pair_cube a hit.
have idx : (i < 128)%N := ltn_trans low (isT : (60 < 128)%N).
have coord := aer_fit_band_inside (aer_fit_cutoff_band family idx) cube0 ne.
have cap : rad i.+1 <= 60*rho by rewrite ler_pM2r // ler_nat.
have center := lt_le_trans coord cap.
have small : norm (a-y) <= 60*t.
  rewrite -(@aer_fit_cell_radius R m D t y dp tp); exact (ltW center).
have first := @aer_fit_pair_inside R m x y r t lo near a small.
have high : norm (h a) <= 88*rho.
  rewrite (@aer_fit_cell_radius R m D r x dp rp); apply: le_trans first _.
  by rewrite ler_pM2r // ler_nat.
have wide : norm (g a) <= 88*rho
  by apply: le_trans (ltW center) _; rewrite ler_pM2r // ler_nat.
have cut88 := @aer_fit_cutoff_band R m n rho cuts b B family 88%N isT.
split.
- by apply: le_trans first _; rewrite ler_pM2r // ler_nat.
- by apply: le_trans small _; rewrite ler_pM2r // ler_nat.
- exact (aer_fit_band_one cut88 high).
- exact (aer_fit_band_one cut88 wide).
split=> //; apply: (aer_fit_ring_one wt); left.
by apply: le_trans wide _; rewrite ler_pM2r // ler_nat.
Qed.
End FitMomentWindow.
