(** OpenAI (2026), Lemma 7.1. The cutoff on the corrected moment *)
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
From OpenAI2026aer Require Import FitPatchData.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitRingCorrection.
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
Variable d : nat.
Local Notation t := d%:Z.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation sizeE := (inner_norm (@euclidean_inner_productP R m)).
Local Notation closed := (@metric_closed_ball R X).
Local Notation sq a := (mul a a).
Variable rho : R.
Local Notation rad i := (((i:nat)%:R:R)*rho).
Hypothesis rp : 0 < rho.
Variables (a : nat -> coeff) (b : coeff) (B : R).
Hypothesis cuts : @aer_fit_cutoffs R m d rho a b B.
Local Notation diff := (@aer_fit_differentiate R m).
Local Notation fourth b := (sq (sq b)).
Variables (chi c : E -> R) (dc : E -> Hom E R^o) (K : R).
Hypotheses (wt : @aer_fit_ring_test R m rho chi c dc K)
  (room : rad 128%N < pi) (tp : 1 <= t).
Local Notation z := (a 88%N).
Hypothesis wide : 4*(rad 128%N) < pi.

(** Source for [aer_fit_ring_cube]: blueprint eq:ce:moment.
    The whole cylinder, including the outer transition
    region, lies in the period cube. *)
Lemma aer_fit_ring_cube x : sizeE x <= 122*rho -> cube x.
Proof.
move=> inside i.
have le : rad 122%N <= rad 128%N by rewrite ler_pM2r // ler_nat.
apply: le_lt_trans (@euclidean_coordinate_norm_bound R m i x) _.
exact (le_lt_trans inside (le_lt_trans le room)).
Qed.

(** Source for [aer_fit_ring_correction]: blueprint eq:ce:moment.
    The cutoff for the corrected moment is supported
    where the original weight is constant. *)
Lemma aer_fit_ring_correction scale x :
  V z x != 0 -> scale*c x = scale.
Proof.
move=> ne.
have location : sizeE x <= 114*rho \/ 122*rho <= sizeE x.
  case: (leP (122*rho) (sizeE x))=> [in0|out]; first by right.
  have loc := aer_fit_band_inside (@aer_fit_cutoff_band R m d rho a b B cuts
    88%N isT) (aer_fit_ring_cube (ltW out)) ne.
  left; apply: le_trans (ltW loc) _; by rewrite ler_pM2r // ler_nat.
by rewrite (aer_fit_ring_one wt location) mulr1.
Qed.

(** Source for [aer_fit_ring_margin]: blueprint eq:ce:moment.
    The rescaled compact tests lie well inside one
    fundamental domain. *)
Lemma aer_fit_ring_margin : 74*rho < pi/2.
Proof.
rewrite ltr_pdivlMr // [74*rho*_]mulrAC.
have eqn : 74*2 = 148 :> R by ring.
rewrite eqn; apply: le_lt_trans _ wide.
by rewrite mulrA (_ : 4*128 = 512 :> R) ?ler_pM2r // ?ler_nat //; ring.
Qed.

(** Source for [aer_fit_ring_test_value]: blueprint eq:ce:moment.
    The smaller moment cutoff is one throughout the
    support of each physical test. *)
Lemma aer_fit_ring_test_value (D : R) x k u :
  0 < D -> rho = D^-1 -> @aer_fit_test R m k u ->
  u (D *: x) != 0 -> V z x = 1.
Proof.
move=> dp eqn [_ empty] ne.
have inside : sizeE (D *: x) < 74.
  case: (ltP (sizeE (D *: x)) 74)=> // le.
  by move: ne; rewrite (empty _ le) eqxx.
rewrite inner_normZ (ger0_norm (ltW dp)) mulrC -ltr_pdivlMr // -eqn in inside.
apply: (aer_fit_band_one (@aer_fit_cutoff_band R m d rho a b B cuts 88%N isT)).
apply: le_trans (ltW inside) _; by rewrite ler_pM2r // ler_nat.
Qed.
End FitRingCorrection.
