(** OpenAI (2026), Lemma 7.1. Compatibility of the periodic tests with the cylinder *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitRingSites.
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
Local Notation z := (a 112%N).


(** Source for [aer_fit_ring_sites]: blueprint eq:ce:moment.
    The weight differs from one only in a region of the
    period cube where the periodic test and its first
    derivatives vanish. *)
Theorem aer_fit_ring_sites x :
  114*rho <= sizeE x <= 122*rho ->
  V z x = 0 /\ forall j, V (diff j z) x = 0.
Proof.
move=> /andP[lo hi].
have le : rad 122%N <= rad 128%N by rewrite ler_pM2r // ler_nat.
have cx : cube x.
  move=> i; apply: le_lt_trans (@euclidean_coordinate_norm_bound R m i x) _.
  exact (le_lt_trans hi (le_lt_trans le room)).
exact (@aer_fit_cutoff_vanish R m d rho rp a b B cuts 112%N x isT tp cx lo).
Qed.

(** Source for [aer_fit_ring_plateau]: blueprint eq:ce:moment.
    The factor used to normalise the mass is constant in
    the plateau identity. *)
Lemma aer_fit_ring_plateau scale x :
  emb (scale*c x) != emb scale ->
  V z x = 0 /\ forall j, V (diff j z) x = 0.
Proof.
move=> ne.
have no : ~ (sizeE x <= 114*rho \/ 122*rho <= sizeE x).
  move=> test.
  by move: ne; rewrite (aer_fit_ring_one wt test) mulr1 eqxx.
apply: aer_fit_ring_sites; apply/andP; split.
- case: (leP (114*rho) (sizeE x))=> // lt; by case: (no (or_introl (ltW lt))).
by case: (leP (sizeE x) (122*rho))=> // lt; case: (no (or_intror (ltW lt))).
Qed.

(** Source for [aer_fit_ring_outside]: blueprint eq:ce:moment.
    The annular gap keeps the supports of both tests
    away from the boundary of the restricted carrier. *)
Lemma aer_fit_ring_outside x :
  116*rho <= sizeE x <= 120*rho ->
  (c x = 0 /\ dc x = 0) /\
  V z x = 0 /\ forall j, V (diff j z) x = 0.
Proof.
move=> hit; split; first exact (aer_fit_ring_zero wt hit).
have [lo hi] := andP hit.
apply: aer_fit_ring_sites; apply/andP; split.
- apply: le_trans _ lo; by rewrite ler_pM2r // ler_nat.
by apply: le_trans hi _; rewrite ler_pM2r // ler_nat.
Qed.
End FitRingSites.
