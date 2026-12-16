(** OpenAI (2026), Lemma 7.1. Cut-offs for the change of fitting scale *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase FitResolvent FitBox FitMonomial FitDilation
  FitEvaluation FitTransform FitRescale FitLaplacian FitIncrement FitDirectional FitTangent
  FitGradientPower FitGradientInterior FitLocalTangent FitMagnification FitQuotient.
From Federer Require Import GrassmannAbbreviations CircularTrigonometryUP CircularTrigonometrySealed
  EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric UniformEllipticCoefficients.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitMagnificationBox.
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
Local Notation wave := (@aer_fit_wave R m).
Local Notation cube := (@aer_fit_cube R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation NO := (inner_norm ip).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation Q := ((m+2)%:Z).
Variable n : nat.
Local Notation T := (n%:Z).
Local Notation D := (n.+1%:Z).
Local Notation M := (m%:R : R).
Local Notation steps := ((m+2+n.+1)%N).


(** Source for [aer_fit_magnification_box]: blueprint ce:fit.
    Inscribe a ball in the plateau of a box cut-off and
    enclose its support in a larger ball. *)
Lemma aer_fit_magnification_box p :
  0 < p -> p+p < pi ->
  exists (v : E -> C) K, [ /\
    0 < K, (forall x, N (v x) <= 1),
    (forall x, NO x <= p -> v x = 1),
    (forall x, v x != 0 -> NO x <= M*(p+p)) &
    forall z : E, (forall i, `|z i| <= 1) -> exists a,
      W D a K /\ forall x, cube x -> V a x = v x*wave z x ].
Proof.
move=> pp room.
have inside i : `|(0:E) i|+p+p < pi by rewrite ffunE normr0 add0r.
have [v [K [kp bound plateau outer expand]]] :=
  @aer_fit_box R m 0 p p n.+1 pp pp inside.
exists v, K; split=> // x.
- move=> hit; apply: plateau=> i.
  rewrite ffunE subr0.
  exact (le_trans (@euclidean_coordinate_norm_bound R m i x) hit).
move=> nz.
apply: le_trans (@euclidean_norm_coordinate_sum R m x) _.
have eqn0 (I : finType) : #|I|%:R*(p+p) = \sum_(j : I) (p+p)
  by rewrite sumr_const mulr_natl.
have eqn := eqn0 [the finType of 'I_m].
rewrite card_ord in eqn; rewrite eqn; apply: ler_sum=> i _.
case: (lerP (p+p) `|x i|)=> [far|lt]; last exact (ltW lt).
have eq0 : v x = 0 by apply: (outer x i); rewrite ffunE subr0.
by rewrite eq0 eqxx in nz.
Qed.

(** Source for [aer_fit_change_scale]: blueprint ce:fit.
    The constant is chosen independently of the old graph,
    the translation and the positive scale ratio. *)
Theorem aer_fit_change_scale p r :
  Q <= T -> 0 < p -> p < r -> r+r < pi ->
  M*(p+p) < r -> M*(r+r) <= 1 ->
  exists C0, 0 < C0 /\ forall a A y (s : R),
    W D a A -> 0 < s -> s <= 1 ->
    exists f, W D f (C0*A) /\
      forall x, NO x <= p -> emb s*V f x = V a (y+s *: x)-V a y.
Proof.
move=> high pp pr room small large.
have rp := lt_trans pp pr.
have near : p+p < pi := lt_trans (ltrD pr pr) room.
have far : r <= pi by lra.
have [v [M0 [mp bound plate cover cut]]] := aer_fit_magnification_box rp room.
have [u [K [kp _ inner out low]]] := aer_fit_magnification_box pp near.
have inc x (hit : NO x < r) := plate x (ltW hit).
have exc x (hit : v x != 0) := le_trans (cover x hit) large.
have tail x (hit : u x != 0) := le_lt_trans (out x hit) small.
pose cost := @aer_fit_gradient_cost R m K ((2^+m*2)*5) K steps.
exists (`|cost|+1); split; first by have := normr_ge0 cost; lra.
move=> a A y s ac sp short.
have [f [fc val]] := @aer_fit_quotient R m n v M0 r high (ltW mp) far cut bound
  inc exc u K p (ltW kp) pr low inner tail a A y s ac sp short.
exists f; split=> //.
have le : cost <= `|cost|+1 by apply: le_trans (ler_norm _) _; rewrite lerDl ler01.
exact (aer_fit_wiener_order (le_refl _)
  (ler_wpM2r (aer_fit_wiener_nonnegative ac) le) fc).
Qed.
End FitMagnificationBox.
