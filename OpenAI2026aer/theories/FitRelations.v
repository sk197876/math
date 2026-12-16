(** OpenAI (2026), Lemma 7.1. Products and derivatives of concentric cutoffs *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitRelations.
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


(** Source for [aer_fit_cutoff_under]: blueprint eq:ce:inverse.
    A single collection suffices at all lower orders. *)
Lemma aer_fit_cutoff_under i T :
  (i < 128)%N -> T <= t -> W T (a i) B /\ W T (sq (a i)) B.
Proof.
move=> hi le.
split.
- exact (aer_fit_wiener_order le (le_refl _) (aer_fit_band_bound (aer_fit_cutoff_band cuts hi))).
exact (aer_fit_wiener_order le (le_refl _) (aer_fit_band_bound (aer_fit_cutoff_square cuts hi))).
Qed.

(** Source for [aer_fit_cutoff_product]: blueprint eq:ce:inverse.
    The gap of one unit of scaled radius suffices for
    the plateau identities. *)
Lemma aer_fit_cutoff_product i j :
  (i < j < 128)%N -> mul (a i) (a j) = a i /\ mul (a i) (sq (a j)) = a i.
Proof.
move=> /andP[ij hj].
have hi := ltn_trans ij hj.
have gap : rad i.+1 <= rad j by rewrite ler_pM2r // ler_nat.
have ci := aer_fit_cutoff_band cuts hi.
exact (conj (aer_fit_band_nested ci (aer_fit_cutoff_band cuts hj) gap)
  (aer_fit_band_nested ci (aer_fit_cutoff_square cuts hj) gap)).
Qed.

(** Source for [aer_fit_cutoff_off]: blueprint eq:ce:inverse.
    Every cutoff and the powers used in the interior
    estimate are disjoint from the auxiliary bump. *)
Lemma aer_fit_cutoff_off i :
  (i < 128)%N ->
  [ /\ mul (a i) b = zero, mul (sq (a i)) b = zero &
    mul (fourth (a i)) b = zero ].
Proof.
move=> hi.
have ci := aer_fit_cutoff_band cuts hi.
have c2 := aer_fit_cutoff_square cuts hi.
have c4 := aer_fit_band_square c2.
have bound := aer_fit_cutoff_bump cuts.
have le : rad i.+1 <= rad 128%N by rewrite ler_pM2r // ler_nat.
have off x sx := @aer_fit_cutoff_bump_off R m d rho a b B cuts x (le_trans sx le).
exact (And3 (aer_fit_band_bump ci bound off)
  (aer_fit_band_bump c2 bound off) (aer_fit_band_bump c4 bound off)).
Qed.

(** Source for [aer_fit_cutoff_vanish]: blueprint eq:ce:moment.
    Differentiate the product with the next cutoff. At
    a point where both factors vanish every first
    derivative vanishes as well. *)
Lemma aer_fit_cutoff_vanish i x :
  (i.+1 < 128)%N -> 1 <= t -> cube x -> rad i.+2 <= sizeE x ->
  V (a i) x = 0 /\ forall j, V (diff j (a i)) x = 0.
Proof.
move=> hi tp cx far.
have h0 := ltn_trans (ltnSn i) hi.
have van k (hk : (k < 128)%N) (le : (k <= i.+1)%N) : V (a k) x = 0.
  case: (eqVneq (V (a k) x) 0)=> // nz.
  have hit := aer_fit_band_inside (aer_fit_cutoff_band cuts hk) cx nz.
  have gap : rad k.+1 <= rad i.+2 by rewrite ler_pM2r // ler_nat ltnS.
  by have := lt_le_trans hit (le_trans gap far); rewrite ltxx.
have first := van i h0 (leqnSn i).
have next := van i.+1 hi (leqnn _).
split=> // j.
have two : (i < i.+1 < 128)%N by rewrite ltnSn hi.
have same := (aer_fit_cutoff_product two).1.
have ac := (aer_fit_cutoff_under h0 tp).1.
have bc := (aer_fit_cutoff_under hi tp).1.
have eqn := @aer_fit_multiply_leibniz R m 0 j (a i) (a i.+1) B B ac bc.
rewrite same in eqn.
have low : (0:int) <= 1 by [].
have ac0 := aer_fit_wiener_order low (le_refl _) ac.
have bc0 := aer_fit_wiener_order low (le_refl _) bc.
have da := @aer_fit_differentiation_bound R m 0 j (a i) B ac.
have db := @aer_fit_differentiation_bound R m 0 j (a i.+1) B bc.
have zero0 := le_refl (0:int).
have ca := aer_fit_multiply_smooth zero0 da bc0.
have cb := aer_fit_multiply_smooth zero0 ac0 db.
by rewrite eqn (aer_fit_value_add x zero0 ca cb)
  (aer_fit_value_multiply x zero0 da bc0) (aer_fit_value_multiply x zero0 ac0 db)
  first next mul0r mulr0 addr0.
Qed.
End FitRelations.
