(** OpenAI (2026), Lemma 7.1. Absolute summability of the scalar cutoff *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From Federer Require Import RealTrigonometryUP CircularTrigonometryUP
  CircularTrigonometrySealed ComplexScalarCoordinateBounds.
From OpenAI2026aer Require Import FitSumUP FitReciprocal.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitCircleWeight.
Variable R : realType.
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation ii := (ComplexScalars.ii R).
Local Notation N := (@complex_modulus R).
Local Notation CR := (restricted_space emb C^o).
Local Notation abs := (@aer_fit_absolute R _ CR N).
Local Notation u n := (1+n%:R:R).
Local Notation v n := (1+ `|n%:~R:R|).
Local Notation step n := (1/(u n)^+2).

(** Source for [aer_fit_circle_half]: blueprint eq:ce:inverse.
    On a half-line the absolute value of the index determines the index. *)
Lemma aer_fit_circle_half (A : {fset int}) :
  ((forall n, n \in A -> 0 <= n) \/ (forall n, n \in A -> n <= 0)) ->
  (\sum_(n <- A) 1/(v n)^+2) <= 2.
Proof.
move=> sign.
have uniq : {in A &, injective absz}.
  move=> i j ai aj same.
  have eqn : `|i| = `|j| :> int := congr1 Posz same.
  case: sign=> h.
  - by rewrite (ger0_norm (h _ ai)) (ger0_norm (h _ aj)) in eqn.
  rewrite (ler0_norm (h _ ai)) (ler0_norm (h _ aj)) in eqn.
  exact (oppr_inj eqn).
have le := @aer_fit_reciprocal R (absz @` A).
rewrite big_imfset //= in le.
under eq_bigr do rewrite -intr_norm.
exact le.
Qed.

(** Source for [aer_fit_circle_reciprocal]: blueprint eq:ce:inverse.
    Split the integers at the origin. *)
Lemma aer_fit_circle_reciprocal (A : {fset int}) :
  (\sum_(n <- A) 1/(v n)^+2) <= 4.
Proof.
rewrite (big_fsetID _ (fun n => 0 <= n)) /=.
have four : (4:R) = 2+2 by ring.
rewrite four; apply: lerD; apply: aer_fit_circle_half.
- left=> n; by rewrite !inE=> /andP[_ pos].
right=> n; rewrite !inE=> /andP[_ neg].
by move: neg; rewrite -ltNge; exact: ltW.
Qed.

(** Source for [aer_fit_circle_weight]: blueprint eq:ce:inverse.
    Bound every finite weighted absolute sum. *)
Definition aer_fit_circle_weight d (a : int -> C) M :=
  forall A : {fset int}, (\sum_(n <- A) (v n)^+d*N (a n)) <= M.
Local Notation W := aer_fit_circle_weight.

(** Source for [aer_fit_circle_absolute]: blueprint eq:ce:inverse.
    Every nonnegative order controls the ordinary absolute sum. *)
Lemma aer_fit_circle_absolute d a M : W d a M -> abs a M.
Proof.
move=> bd A; apply: le_trans _ (bd A); apply: ler_sum=> n _.
have one : 1 <= v n by rewrite lerDl normr_ge0.
exact (ler_peMl (complex_modulus_ge0 _) (exprn_ege1 d one)).
Qed.

(** Source for [aer_fit_circle_decay]: blueprint eq:ce:inverse.
    Two powers of decay beyond the desired order suffice. *)
Theorem aer_fit_circle_decay d (a : int -> C) M :
  0 <= M -> (forall n, (v n)^+d.+2*N (a n) <= M) ->
  W d a (4*M).
Proof.
move=> mp decay A; apply: le_trans _ (ler_wpM2r mp (aer_fit_circle_reciprocal A)).
rewrite mulr_suml; apply: ler_sum=> n _.
have pos : 0 < v n by have := normr_ge0 (n%:~R:R); lra.
rewrite mul1r [_^-1*M]mulrC ler_pdivlMr ?exprn_gt0 //.
rewrite mulrAC -exprD addn2.
exact (decay n).
Qed.
End FitCircleWeight.
