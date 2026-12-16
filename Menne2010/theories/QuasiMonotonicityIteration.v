(** Menne (2010), proof of Lemma 3.9, p. 384.
    Iterate the estimate on the interval [lambda^2 r, lambda r]
    by replacing the outer radius with lambda times that radius. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology normedtype sequences lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section QuasiMonotonicityIteration.
Variable R : realType.
Variables (P : R -> Prop) (lambda r : R).

Theorem menne_3_9_radial_iteration :
  0 < lambda < 1 -> 0 < r -> P r ->
  (forall a : R, 0 < a -> a <= r -> P a -> forall t : R, lambda^+2*a <= t <= lambda*a -> P t) ->
  forall t : R, 0 < t <= lambda*r -> P t.
Proof.
move=> /andP [l0 l1] r0 h0 interval t /andP [t0 t_le].
pose s k := lambda^+k*r.
have sr0 : s 0 = r by rewrite /s expr0 mul1r.
have sr1 : s 1 = lambda*r by rewrite /s expr1.
have next k : s k.+1 = lambda*s k by rewrite /s exprS mulrA.
have next2 k : s k.+2 = lambda^+2*s k.
  by rewrite !next expr2 mulrA.
have s0 k : 0 < s k by rewrite /s mulr_gt0 ?exprn_gt0.
have smaller k : s k.+1 <= s k.
  by move: (ler_wpM2r (ltW (s0 k)) (ltW l1)); rewrite -next mul1r.
have outer k : s k <= r.
  elim: k=> [|k IH]; first by rewrite sr0.
  exact: le_trans (smaller k) IH.
have anchor k : P (s k).
  elim: k=> [|k IH]; first by rewrite sr0.
  apply: (@interval (s k) (s0 k) (outer k) IH).
  by rewrite -next -next2 smaller lexx.
have covers k : s k.+2 <= t -> P t.
  elim: k=> [|k IH].
  - by rewrite next2 sr0=> h; exact: (@interval r r0 (lexx _) h0 t (ltac:(by rewrite h t_le))).
  - move=> low.
    have [above|below] := leP (s k.+2) t; first exact: IH.
    apply: (@interval (s k.+1) (s0 _) (outer _) (anchor _) t).
    by rewrite -next -next2 low (ltW below).
have norm_lambda : `|lambda| < 1 by rewrite ger0_norm ?ltW.
have cvg : (fun k : nat => (lambda^+k : R^o)) @ \oo --> 0 := cvg_expr norm_lambda.
have positive_ratio : 0 < t/r by rewrite divr_gt0.
have [N _ hN] := (@cvgrPdist_lt R R^o _ _ _ (fun k : nat => lambda^+k) 0).1 cvg (t/r) positive_ratio.
have enough : (N <= N.+2)%N := leq_trans (leqnSn N) (leqnSn N.+1).
have near := hN N.+2 enough.
have tiny : s N.+2 < t.
  rewrite /s -ltr_pdivlMr //.
  change (is_true (`|0-lambda^+N.+2| < t/r)) in near.
  by move: near; rewrite sub0r normrN ger0_norm ?exprn_ge0 ?ltW.
exact: covers N (ltW tiny).
Qed.

End QuasiMonotonicityIteration.
