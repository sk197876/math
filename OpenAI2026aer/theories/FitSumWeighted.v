(** OpenAI (2026), Lemma 7.1. Weighted sums and finite sections of a double series *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From OpenAI2026aer Require Import FitSumUP FitSumLinearity FitSumReindex.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitSumWeighted.
Variables (R : realType) (I : choiceType) (X : lmodType R).
Variable N : X -> R.
Variable J : choiceType.


(** Source for [aer_fit_weighted]: blueprint eq:ce:inverse.
    Use finite sums of weighted norms to describe all the
    regularity orders, including negative orders. *)
Definition aer_fit_weighted (w : I -> R) (f : I -> X) (C : R) :=
  forall A : {fset I}, (\sum_(i <- A) w i*N (f i)) <= C.

(** Source for [aer_fit_finite_approximation]: blueprint
    eq:ce:inverse. For finitely many convergent families a
    single finite set suffices for all approximations. *)
Lemma aer_fit_finite_approximation (A : {fset I}) (g : I -> R)
    (u : I -> {fset J} -> R) :
  (forall i, i \in A -> forall e : R, 0 < e ->
    exists B : {fset J}, forall D : {fset J}, B `<=` D -> g i <= u i D+e) ->
  forall e : R, 0 < e ->
    exists B : {fset J}, forall D : {fset J}, B `<=` D ->
      (\sum_(i <- A) g i) <= (\sum_(i <- A) u i D)+e.
Proof.
elim/fset1U_rect: A=> [|i A out ih] hx e ep.
- by exists fset0=> D _; rewrite !big_seq_fset0 add0r; exact (ltW ep).
have half : 0 < e/2 by lra.
have [B old] := ih (fun j aj => hx j (fsubsetP (fsubsetU1 i A) j aj)) _ half.
have [C new] := hx i (fset1U1 _ _) _ half.
exists (B `|` C)=> D sub.
have h := lerD (new D (fsubset_trans (fsubsetUr B C) sub))
  (old D (fsubset_trans (fsubsetUl B C) sub)).
by rewrite !big_fsetU1 //; rewrite [in leRHS]addrACA -splitr in h.
Qed.

(** Source for [aer_fit_weighted_rows]: blueprint eq:ce:inverse.
    The finite rectangular bounds pass to the weighted sum of
    the row limits. *)
Theorem aer_fit_weighted_rows (gn : is_real_norm N)
    (w : I -> R) (f : I -> J -> X) (g : I -> X) (C : R) :
  (forall i, 0 < w i) ->
  (forall i, aer_fit_sum N (f i) (g i)) ->
  (forall A : {fset I}, forall B : {fset J},
    (\sum_(i <- A) \sum_(j <- B) w i*N (f i j)) <= C) ->
  aer_fit_weighted w g C.
Proof.
move=> pos lim bd A.
pose u i (B : {fset J}) := \sum_(j <- B) w i*N (f i j).
have near := @aer_fit_finite_approximation A (fun i => w i*N (g i)) u.
have ready i (ai : i \in A) e (ep : 0 < e) :
    exists B : {fset J}, forall D : {fset J}, B `<=` D -> w i*N (g i) <= u i D+e.
  have [B tail] := lim i _ (divr_gt0 ep (pos i)).
  exists B=> D sub.
  pose y := \sum_(j <- D) f i j.
  have h : N (y-g i) < e/w i := tail D sub.
  rewrite ltr_pdivlMr // mulrC in h.
  have tri := real_seminorm_triangle gn.1 y (g i-y).
  rewrite addrC subrK (real_seminorm_subtract gn.1 (g i) y) in tri.
  apply: le_trans (ler_wpM2l (ltW (pos i)) tri) _.
  rewrite mulrDr /u -mulr_sumr.
  exact (lerD (ler_wpM2l (ltW (pos i)) (aer_fit_norm_finite_sum gn D (f i))) (ltW h)).
rewrite leNgt; apply/negP=> high.
pose z := \sum_(i <- A) w i*N (g i).
have top : C < z := high.
have h : 0 < (z-C)/2 by lra.
have [B large] := near ready _ h.
have le : z <= C+(z-C)/2 := le_trans (large B (fsubset_refl _))
  (lerD (bd A B) (le_refl _)).
by lra.
Qed.

(** Source for [aer_fit_rectangle_bound]: blueprint eq:ce:inverse.
    Every finite partial sum of a nonnegative double series
    is bounded by the sum over a finite rectangle. *)
Lemma aer_fit_rectangle_bound (u : I * J -> R) C :
  (forall p, 0 <= u p) ->
  (forall A : {fset I}, forall B : {fset J},
    (\sum_(i <- A) \sum_(j <- B) u (i,j)) <= C) ->
  forall D : {fset I * J}, (\sum_(p <- D) u p) <= C.
Proof.
move=> nn bd D.
pose A := fst @` D.
pose B := snd @` D.
have sub := @aer_fit_rectangle_cover I J D A B (fsubset_refl _) (fsubset_refl _).
have le := bd A B.
rewrite -aer_fit_sum_rectangle (aer_fit_sum_partition _ sub) in le.
apply: le_trans _ le.
by rewrite lerDl; apply: sumr_ge0=> p _; exact (nn p).
Qed.
End FitSumWeighted.
