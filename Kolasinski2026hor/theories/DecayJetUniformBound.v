(** Kolasiński, Lemma 10.5, equation (jet-bounded).
    Sum the adjacent-scale estimates up to the first
    dyadic radius lying above one quarter of the upper radius. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring.
From Federer Require Import RealNormUP GeometricPowerBounds
  RealPower RealPowerExponentOrder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetUniformBound.
Variables (R : realType) (X : Type) (Y : lmodType R) (N : Y -> R) (hN : is_real_norm N).
Variables (B : R -> set X) (f : R -> X -> Y) (r p Gamma M : R).
Local Notation P s := (real_power s p).
Local Notation scale s j := ((2:R)^+j*s).

Theorem mk2_10_5_jet_bounded_of_adjacent_scales :
  0 < r -> 1 <= p -> 0 <= Gamma ->
  (forall s t, s <= t -> B s `<=` B t) ->
  (forall s, 0 < s < r -> 2*s < r -> forall x, B s x ->
    N (f s x-f (2*s) x) <= Gamma*P s) ->
  (forall s, r/4 <= s < r -> forall x, B s x -> N (f s x) <= M) ->
  forall s, 0 < s < r -> forall x, B s x -> N (f s x) <= M+Gamma*P r.
Proof.
move=> r0 p1 Gamma0 nested adjacent anchor s /andP[s0 sr] x Bx.
have two0 := @ltr0n R 2.
have p0 := lt_le_trans ltr01 p1.
have expand j : scale s j.+1 = 2*scale s j by rewrite exprS -mulrA.
have s_range j : 0 < scale s j := mulr_gt0 (exprn_gt0 j two0) s0.
have s_le j : s <= scale s j.
  have compare := exprn_ege1 j (ler1n R 2).
  by have h := @ler_wpM2r R s (ltW s0) _ _ compare; rewrite mul1r in h.
have step t : 0 < t -> P t <= P (2*t)-P t.
  move=> t0; rewrite lerBrDl.
  have pow2 : (2:R) <= P 2.
    have h := @real_power_exponent_order_above_one R 2 1 p (ler1n R 2) p1.
    by rewrite real_power_one_exponent ?ler0n in h.
  have twice : P t+P t = (2:R)*P t by rewrite mulr_natl mulr2n.
  rewrite twice (@real_power_product R 2 t p (ler0n R 2) (ltW t0)).
  exact: (@ler_wpM2r R (P t) (real_power_nonnegative _ _) _ _ pow2).
have crosses : exists j, r/4 <= scale s j.
  have [j hj] := @geometric_powers_unbounded R 2 (r/4/s) (ltr1n R 2).
  exists j; apply: ltW; by move: hj; rewrite ltr_pdivrMr.
have [j above least] := ex_minnP crosses.
have target_lt : scale s j < r.
  case: j above least=> [|j] above least; first by rewrite expr0 mul1r.
  have prev : scale s j < r/4.
    rewrite ltNge; apply/negP=> h.
    by move: (least j h); rewrite leqNgt ltnSn.
  rewrite expand.
  have prev' : 2*scale s j < 2*(r/4) by rewrite (ltr_pM2l two0).
  apply: lt_le_trans prev' _.
  have half : 2*(r/4)=r/2 by field.
  by rewrite half ler_pdivrMr ?ltr0n // -[leLHS]mulr1 ler_pM2l // ler1n.
have telescopes j' : scale s j' < r ->
    N (f s x-f (scale s j') x) <= Gamma*(P (scale s j')-P s).
  elim: j'=> [|j' ih] j_lt.
  - by rewrite expr0 mul1r !subrr (real_seminorm_zero hN.1) mulr0 lexx.
  have prev_le : scale s j' <= scale s j'.+1.
    rewrite expand.
    have h := @ler_wpM2r R (scale s j') (ltW (s_range j')) _ _ (ler1n R 2).
    by rewrite mul1r in h.
  have prev_lt := le_lt_trans prev_le j_lt.
  have adjacent_bound := adjacent (scale s j') (andb_true_intro (conj (s_range j') prev_lt))
    (ltac:(by rewrite -expand)) x (nested _ _ (s_le j') x Bx).
  rewrite -expand in adjacent_bound.
  have bound := @ler_wpM2l R Gamma Gamma0 _ _ (step _ (s_range j')).
  rewrite -expand in bound.
  have same : f s x-f (scale s j'.+1) x =
      (f s x-f (scale s j') x)+(f (scale s j') x-f (scale s j'.+1) x) by rewrite addrA subrK.
  rewrite same; apply: le_trans (real_seminorm_triangle hN.1 _ _) _.
  have h := lerD (ih prev_lt) (le_trans adjacent_bound bound).
  have join : Gamma*(P (scale s j')-P s)+Gamma*(P (scale s j'.+1)-P (scale s j')) =
      Gamma*(P (scale s j'.+1)-P s) by ring.
  by rewrite join in h.
have comparison := telescopes j target_lt.
have h_anchor := anchor (scale s j) (andb_true_intro (conj above target_lt)) x (nested _ _ (s_le j) x Bx).
have same : f s x = (f s x-f (scale s j) x)+f (scale s j) x by rewrite subrK.
rewrite {1}same; apply: le_trans (real_seminorm_triangle hN.1 _ _) _.
apply: le_trans (lerD comparison h_anchor) _.
rewrite addrC lerD2l; apply: (@ler_wpM2l R Gamma Gamma0).
apply: le_trans _ (@real_power_monotone R _ _ p (ltW (s_range j)) (ltW target_lt) p0).
by rewrite lerBlDr lerDl real_power_nonnegative.
Qed.

End DecayJetUniformBound.
