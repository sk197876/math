(** OpenAI (2026), Lemma 7.1. Concentric cutoffs for the projected equations *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitEvaluation
  FitAlgebraLaws FitConjugate FitPatches FitBall FitIdentity FitBump.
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

Section FitConcentric.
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


(** Source for [aer_fit_band]: blueprint eq:ce:inverse.
    The two radii specify the plateau and a containing
    ball in the period cube. The mass test uses the sign
    condition. *)
Record aer_fit_band (r u : R) (a : coeff) (A : R) : Prop := {
  aer_fit_band_bound : W t a A;
  aer_fit_band_real : star a = a;
  aer_fit_band_positive : forall x, exists q, 0 <= q /\ V a x = emb q;
  aer_fit_band_one : forall x, sizeE x <= r -> V a x = 1;
  aer_fit_band_inside : forall x, cube x -> V a x != 0 -> sizeE x < u
}.

(** Source for [aer_fit_band_exists]: blueprint eq:ce:inverse.
    Multiply the cutoff by its conjugate to obtain the
    required sign without enlarging the support. *)
Lemma aer_fit_band_exists r u :
  0 <= r -> r < u -> u < pi ->
  exists a A, aer_fit_band r u a A.
Proof.
move=> rp ru up.
have [a [A [ac real one support]]] := @aer_fit_ball_cutoff R m d r u rp ru up.
have tp : 0 <= t by [].
have bc := aer_fit_conjugate_bound ac.
have smooth : W `|t| a A by rewrite (ger0_norm tp).
exists (mul a (star a)), (A*A); constructor.
- exact (aer_fit_multiply_smooth tp ac bc).
- by rewrite (aer_fit_conjugate_product smooth bc) aer_fit_conjugate_twice
    (aer_fit_multiply_commute tp bc ac).
- move=> x; exists ((N (V a x))^+2); split; first exact (sqr_ge0 _).
  by rewrite (aer_fit_value_multiply x tp ac bc)
    (aer_fit_conjugate_value x tp ac) complex_modulus_sqr mul_conjugate.
- move=> x sx.
  by rewrite (aer_fit_value_multiply x tp ac bc) real (one x sx) mul1r.
move=> x cx nz; apply: (support x cx); apply/eqP=> off.
by move: nz; rewrite (aer_fit_value_multiply x tp ac bc) off mul0r eqxx.
Qed.

Variables (r u : R) (a : coeff) (A : R).
Hypothesis cut : aer_fit_band r u a A.

(** Source for [aer_fit_band_widen]: blueprint eq:ce:inverse.
    Use one bound for a finite collection of cutoffs. *)
Lemma aer_fit_band_widen B : A <= B -> aer_fit_band r u a B.
Proof.
move=> le; have [ac real pos one support] := cut.
constructor=> //; exact (aer_fit_wiener_order (le_refl _) le ac).
Qed.

(** Source for [aer_fit_band_square]: blueprint eq:ce:inverse.
    The square has the same plateau and support bounds. *)
Lemma aer_fit_band_square : aer_fit_band r u (sq a) (A*A).
Proof.
have [ac real pos one support] := cut.
have tp : 0 <= t by [].
have smooth : W `|t| a A by rewrite (ger0_norm tp).
constructor.
- exact (aer_fit_multiply_smooth tp ac ac).
- by rewrite (aer_fit_conjugate_product smooth ac) real.
- move=> x; have [q [qp eqn]] := pos x.
  exists (q*q); split; first exact (mulr_ge0 qp qp).
  by rewrite (aer_fit_value_multiply x tp ac ac) eqn rmorphM.
- by move=> x sx; rewrite (aer_fit_value_multiply x tp ac ac) (one x sx) mul1r.
move=> x cx nz; apply: (support x cx); apply/eqP=> off.
by move: nz; rewrite (aer_fit_value_multiply x tp ac ac) off mul0r eqxx.
Qed.

(** Source for [aer_fit_band_nested]: blueprint eq:ce:inverse.
    The interior multiplier absorbs the exterior one. *)
Lemma aer_fit_band_nested r0 u0 b B :
  aer_fit_band r0 u0 b B -> u <= r0 -> mul a b = a.
Proof.
move=> bc le.
have tp : 0 <= t by [].
apply: (aer_fit_support_identity tp (aer_fit_band_bound cut) (aer_fit_band_bound bc)).
move=> x cx nz; apply: (aer_fit_band_one bc).
exact (le_trans (ltW (aer_fit_band_inside cut cx nz)) le).
Qed.

(** Source for [aer_fit_band_bump]: blueprint eq:ce:inverse.
    The auxiliary bump in the right inverse vanishes on
    the smaller ball. *)
Lemma aer_fit_band_bump b B :
  W t b B -> (forall x, sizeE x <= u -> V b x = 0) -> mul a b = zero.
Proof.
move=> bc off.
have tp : 0 <= t by [].
apply: (aer_fit_disjoint_identity tp (aer_fit_band_bound cut) bc)=> x cx nz.
exact (off x (ltW (aer_fit_band_inside cut cx nz))).
Qed.
End FitConcentric.
