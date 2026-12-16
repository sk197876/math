(** OpenAI (2026), Lemma 7.1. Injective reindexing and sums over rectangles *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From OpenAI2026aer Require Import FitSumUP FitSumLinearity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitSumReindex.
Variables (R : realType) (I : choiceType) (X : lmodType R).
Variable N : X -> R.
Variable J : choiceType.


(** Source for [aer_fit_sum_injective]: blueprint eq:ce:inverse.
    An injection of the index set identifies a finite sum
    with the sum over its image. *)
Lemma aer_fit_sum_injective (h : J -> I) (f : I -> X)
    (A : {fset J}) :
  injective h ->
  (\sum_(i <- h @` A) f i) = \sum_(j <- A) f (h j).
Proof.
move=> inj; rewrite big_imfset //=.
by move=> i j _ _; exact: inj.
Qed.

(** Source for [aer_fit_sum_permutation]: blueprint eq:ce:inverse.
    A change of variables with a two-sided inverse preserves
    the sum. *)
Lemma aer_fit_sum_permutation (h : J -> I) (g : I -> J) (f : I -> X) (x : X) :
  cancel h g -> cancel g h ->
  aer_fit_sum N f x -> aer_fit_sum N (fun j => f (h j)) x.
Proof.
move=> hg gh sf e ep.
have [A tail] := sf e ep.
exists (g @` A)=> B ab.
rewrite -(aer_fit_sum_injective f B (can_inj hg)).
apply: tail; apply/fsubsetP=> i ai.
have hit : g i \in B by apply: (fsubsetP ab); apply/imfsetP; exists i.
by apply/imfsetP; exists (g i); rewrite ?gh.
Qed.

(** Source for [aer_fit_absolute_injective]: blueprint eq:ce:inverse.
    The absolute bound for a subfamily is no greater than the
    bound for the whole family. *)
Lemma aer_fit_absolute_injective (h : J -> I) (f : I -> X) C :
  injective h -> aer_fit_absolute N f C ->
  aer_fit_absolute N (fun j => f (h j)) C.
Proof.
move=> inj bd A.
have le := bd (h @` A).
rewrite big_imfset /= in le; first exact le.
by move=> i j _ _; exact: inj.
Qed.

(** Source for [aer_fit_sum_rectangle]: blueprint eq:ce:inverse.
    The sum over a finite rectangle can be evaluated row by row. *)
Lemma aer_fit_sum_rectangle (Y : zmodType) (f : I * J -> Y)
    (A : {fset I}) (B : {fset J}) :
  (\sum_(p <- [fset ((i:I),(j:J)) | i in A, j in B]) f p) =
  \sum_(i <- A) \sum_(j <- B) f (i,j).
Proof.
rewrite big_imfset2 //=.
by move=> [i j] [k l] _ _ /= [-> ->].
Qed.

(** Source for [aer_fit_rectangle_cover]: blueprint eq:ce:inverse.
    Every finite set of pairs lies in the product of its
    coordinate projections. *)
Lemma aer_fit_rectangle_cover (D : {fset I * J}) (A : {fset I}) (B : {fset J}) :
  fst @` D `<=` A -> snd @` D `<=` B ->
  D `<=` [fset ((i:I),(j:J)) | i in A, j in B].
Proof.
move=> ax by'; apply/fsubsetP=> [[i j]] hit.
have ai : i \in A.
  by apply: (fsubsetP ax); apply/imfsetP; exists (i,j).
have bj : j \in B.
  by apply: (fsubsetP by'); apply/imfsetP; exists (i,j).
by apply/imfset2P; exists i=> //; exists j.
Qed.

(** Source for [aer_fit_sum_rows]: blueprint eq:ce:inverse.
    First take the limit along each row. Approximate a finite
    sum of row limits by taking the same finite set of columns
    in every row. *)
Theorem aer_fit_sum_rows (gn : is_real_norm N)
    (f : I * J -> X) (g : I -> X) x :
  aer_fit_sum N f x ->
  (forall i, aer_fit_sum N (fun j => f (i,j)) (g i)) ->
  aer_fit_sum N g x.
Proof.
move=> sf sg e ep.
have h : 0 < e/2 by lra.
have [D tail] := sf _ h.
exists (fst @` D)=> A sub.
have rows := @aer_fit_sum_finite_exchange R J X N gn I A
  (fun i j => f (i,j)) g (fun i _ => sg i).
have [B approx] := rows _ h.
pose C := B `|` (snd @` D).
have first := tail _ (aer_fit_rectangle_cover sub (fsubsetUr B (snd @` D))).
have second := approx C (fsubsetUl B (snd @` D)).
rewrite aer_fit_sum_rectangle in first.
rewrite exchange_big in second.
pose z := \sum_(i <- A) \sum_(j <- C) f (i,j).
pose y := \sum_(i <- A) g i.
have tri := real_seminorm_triangle gn.1 (y-z) (z-x).
rewrite addrA subrK (real_seminorm_subtract gn.1 y z) in tri.
apply: le_lt_trans tri _.
rewrite [e]splitr.
exact (ltrD second first).
Qed.
End FitSumReindex.
