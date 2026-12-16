(** OpenAI (2026), Lemma 7.1. A single bound for the nested balls *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitEvaluation
  FitAlgebraLaws FitConjugate FitPatches FitBall FitIdentity FitBump FitConcentric.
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

Section FitCutoffs.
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


(** Source for [aer_fit_band_list]: blueprint eq:ce:inverse.
    The norm bound covers the squares as well as the
    original cutoffs. *)
Lemma aer_fit_band_list n :
  rad n < pi ->
  exists (a : nat -> coeff) B, 0 < B /\
    forall i, (i < n)%N -> (@aer_fit_band R m d (rad i) (rad i.+1)) (a i) B /\ (@aer_fit_band R m d (rad i) (rad i.+1)) (sq (a i)) B.
Proof.
elim: n=> [|n ih] room.
- by exists (fun _ => zero), 1; split; first exact ltr01.
have le : rad n < rad n.+1 by rewrite ltr_pM2r // ltr_nat.
have [a [B [bp cut]]] := ih (lt_trans le room).
have [b [D bc]] := @aer_fit_band_exists R m d (rad n) (rad n.+1)
  (mulr_ge0 (ler0n R n) (ltW rp)) le room.
pose K := Num.max B (Num.max D (D*D)).
have old : B <= K by rewrite /K le_max lexx.
have new : D <= K by rewrite /K !le_max lexx orbT.
have two : D*D <= K by rewrite /K !le_max lexx !orbT.
exists (fun i => if i == n then b else a i), K; split; first exact (lt_le_trans bp old).
move=> i; rewrite ltnS=> hi.
case: ifP=> [/eqP ->|neq].
- exact (conj (aer_fit_band_widen bc new) (aer_fit_band_widen (aer_fit_band_square bc) two)).
have hit : (i < n)%N by rewrite ltn_neqAle neq hi.
have [c1 c2] := cut i hit.
exact (conj (aer_fit_band_widen c1 old) (aer_fit_band_widen c2 old)).
Qed.

(** Source for [aer_fit_cutoffs]: blueprint eq:ce:inverse.
    The interior cutoffs and the auxiliary bump of the
    inverse can be fixed simultaneously. *)
Record aer_fit_cutoffs (a : nat -> coeff) (b : coeff) (B : R) : Prop := {
  aer_fit_cutoff_price : 0 < B;
  aer_fit_cutoff_band : forall i, (i < 128)%N -> (@aer_fit_band R m d (rad i) (rad i.+1)) (a i) B;
  aer_fit_cutoff_square : forall i, (i < 128)%N -> (@aer_fit_band R m d (rad i) (rad i.+1)) (sq (a i)) B;
  aer_fit_cutoff_bump : W t b B;
  aer_fit_cutoff_bump_real : star b = b;
  aer_fit_cutoff_bump_unit : b 0 = 1;
  aer_fit_cutoff_bump_off : forall x, sizeE x <= rad 128%N -> V b x = 0
}.

(** Source for [aer_fit_cutoffs_exist]: blueprint eq:ce:inverse.
    The rescaled chart is chosen small enough that the
    bump can be translated away from the working ball. *)
Theorem aer_fit_cutoffs_exist :
  (0 < m)%N -> 4*(rad 128%N) < pi ->
  exists a b B, aer_fit_cutoffs a b B.
Proof.
move=> mp room.
have sp : 0 < rad 128%N by rewrite mulr_gt0 // ltr0n.
have top : rad 128%N < pi by lra.
have [a [B [bp cuts]]] := aer_fit_band_list top.
have [b [D [bc real unit off]]] := @aer_fit_bump R m d (rad 128%N) mp sp room.
pose K := Num.max B D.
have le : B <= K by rewrite /K le_max lexx.
have ge : D <= K by rewrite /K le_max lexx orbT.
exists a, b, K; constructor=> //.
- exact (lt_le_trans bp le).
- by move=> i hi; exact (aer_fit_band_widen (cuts i hi).1 le).
- by move=> i hi; exact (aer_fit_band_widen (cuts i hi).2 le).
exact (aer_fit_wiener_order (le_refl _) ge bc).
Qed.
End FitCutoffs.
