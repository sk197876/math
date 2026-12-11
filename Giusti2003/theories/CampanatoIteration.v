(** Giusti (2003), Lemma 7.3, p. 229. The geometric induction sums the
    error term in (7.41). It bounds the sequence at the geometric
    radii before the comparison within each interval. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions reals ring.
From Federer Require Import GeometricPowerBounds.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section CampanatoIteration.
Variable R : realType.

Lemma giusti_7_3_geometric_induction (u : nat -> R) (a b : R) :
  0 <= a -> (forall k, u k.+1 <= a*u k+b) ->
  forall k, u k <= a^+k*u 0%N + b*\sum_(i < k) a^+i.
Proof.
move=> ha hStep k; elim: k=> [|k hK].
- by rewrite expr0 mul1r big_ord0 mulr0 addr0.
apply: le_trans (hStep k) _.
apply: le_trans (lerD (ler_wpM2l ha hK) (lexx b)) _.
have eSum : \sum_(i < k.+1) a^+i = 1 + a*\sum_(i < k) a^+i.
  rewrite big_ord_recl expr0 mulr_sumr.
  congr (1+_); apply: eq_bigr=> i _.
  by rewrite /= exprS.
rewrite eSum exprS.
have -> : a*(a^+k*u 0%N+b*\sum_(i < k) a^+i)+b =
    a*a^+k*u 0%N+b*(1+a*\sum_(i < k) a^+i) by ring.
exact: lexx.
Qed.

Lemma giusti_7_3_geometric_sum (a : R) k :
  (1-a)*(\sum_(i < k) a^+i) = 1-a^+k.
Proof.
elim: k=> [|k hK]; first by rewrite big_ord0 mulr0 expr0 subrr.
have eSum : \sum_(i < k.+1) a^+i = 1 + a*\sum_(i < k) a^+i.
  rewrite big_ord_recl expr0 mulr_sumr.
  congr (1+_); apply: eq_bigr=> i _.
  by rewrite /= exprS.
rewrite eSum mulrDr mulr1 mulrCA hK exprS.
ring.
Qed.

Theorem giusti_7_3_geometric_iteration_bound (u : nat -> R) (a b : R) :
  0 <= a -> a < 1 -> 0 <= b -> 0 <= u 0%N ->
  (forall k, u k.+1 <= a*u k+b) ->
  forall k, u k <= u 0%N+b/(1-a).
Proof.
move=> ha ha1 hb hu hStep k.
apply: le_trans (@giusti_7_3_geometric_induction u a b ha hStep k) _.
have hSum : \sum_(i < k) a^+i <= (1-a)^-1.
  have hd : 0 < 1-a by rewrite subr_gt0.
  rewrite -(@ler_pM2l R (1-a) hd _ _) mulfV ?gt_eqF // giusti_7_3_geometric_sum.
  by rewrite lerBlDr lerDl exprn_ge0.
have haK := @exprn_ile1 R k a ha (ltW ha1).
have hU := ler_wpM2r hu haK.
rewrite mul1r in hU.
exact: lerD hU (ler_wpM2l hb hSum).
Qed.

Lemma giusti_7_3_scale_interval (tau outer inner : R) :
  0 < tau -> tau < 1 -> 0 < outer -> 0 < inner -> inner <= outer ->
  exists k : nat, (tau^+k.+1*outer < inner) /\ (inner <= tau^+k*outer).
Proof.
move=> ht ht1 hOuter hInner hR.
have hInv : 1 < tau^-1 by rewrite -[tau^-1]mul1r ltr_pdivlMr // mul1r.
have [N hN] := @geometric_powers_unbounded R tau^-1 (outer/inner) hInv.
have hEx : exists j, tau^+j*outer < inner.
  exists N.
  have hP : 0 < (tau^-1)^+N by rewrite exprn_gt0 ?invr_gt0.
  have e : tau^+N*outer = outer/(tau^-1)^+N by rewrite exprVn invrK mulrC.
  rewrite e ltr_pdivrMr //.
  by move: hN; rewrite ltr_pdivrMr // mulrC.
have [j hj hMin] := ex_minnP hEx.
case: j hj hMin=> [|k] hj hMin.
- by move: (lt_le_trans hj hR); rewrite expr0 mul1r ltxx.
exists k; split=> //.
rewrite leNgt; apply/negP=> hDrop.
by move: (hMin k hDrop); rewrite ltnn.
Qed.
End CampanatoIteration.
