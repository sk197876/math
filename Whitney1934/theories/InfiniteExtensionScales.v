(** Whitney (1934), §12, pp. 71–73. Choose the scales for
    increasing the Taylor degree and identify the band that
    contains a positive distance to the closed set. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section InfiniteExtensionScales.
Variable R : realType.
Variable C : nat -> R.

Theorem whitney_12_infinite_extension_scales :
  (forall n, 0 <= C n) ->
  exists delta : nat -> R,
    [ /\ (forall n, 0 < delta n),
      (forall n, delta n.+1 < delta n/2),
      (forall n, C n*delta n < ((2:R)^+n)^-1) &
      forall t, 0 < t < delta 0%N -> exists n, delta n.+1 <= t < delta n ].
Proof.
move=> C0.
pose cap n := (((2:R)^+n)*(1+C n))^-1.
pose delta := fix delta n :=
  if n is m.+1 then Num.min (delta m/4) (cap n) else Num.min (1/2) (cap n).
have denom0 n : 0 < 1+C n.
  apply: lt_le_trans ltr01 _; by rewrite lerDl C0.
have cap0 n : 0 < cap n.
  by rewrite /cap invr_gt0 mulr_gt0 ?exprn_gt0 ?ltr0n ?denom0.
have delta0 n : 0 < delta n.
  elim: n=> [|n ih] /=.
  - by rewrite lt_min cap0 divr_gt0 ?ltr0n.
  - by rewrite lt_min cap0 divr_gt0 ?ltr0n.
have delta_cap n : delta n <= cap n.
  case: n=> [|n].
  - change (Num.min (1/2) (cap 0%N) <= cap 0%N).
    by rewrite ge_min lexx orbT.
  - change (Num.min (delta n/4) (cap n.+1) <= cap n.+1).
    by rewrite ge_min lexx orbT.
have step n : delta n.+1 <= delta n/4.
  change (Num.min (delta n/4) (cap n.+1) <= delta n/4).
  by rewrite ge_min lexx.
have half n : delta n.+1 < delta n/2.
  apply: le_lt_trans (step n) _.
  by have := delta0 n; lra.
have small n : C n*delta n < ((2:R)^+n)^-1.
  apply: le_lt_trans (ler_wpM2l (C0 n) (delta_cap n)) _.
  have two0 : 0 < ((2:R)^+n)^-1 by rewrite invr_gt0 exprn_gt0.
  have ratio : C n/(1+C n) < 1.
    by rewrite ltr_pdivrMr ?denom0 // mul1r; lra.
  by rewrite /cap invfM mulrA (mulrAC (C n)) -[X in _ < X]mul1r (ltr_pM2r two0).
have reciprocal n : delta n <= (n.+1%:R)^-1.
  elim: n=> [|n ih].
  - change (Num.min (1/2) (cap 0%N) <= (1:R)^-1).
    by rewrite invr1 ge_min; apply/orP; left; rewrite ler_pdivrMr ?ltr0n // mul1r ler1n.
  - apply: le_trans (step n) _.
    have quarter0 : 0 <= (4:R)^-1 by rewrite invr_ge0 ler0n.
    apply: le_trans (@ler_wpM2r R (4:R)^-1 quarter0 _ _ ih) _.
    have left0 : 0 < (n.+1%:R:R)*4 by rewrite mulr_gt0 ?ltr0n.
    have right0 : 0 < (n.+2%:R:R) by rewrite ltr0n.
    rewrite -invfM (@lef_pV2 R _ _ left0 right0).
    have n0 : 0 <= (n%:R:R) by rewrite ler0n.
    rewrite -!natr1; lra.
exists delta; split=> // t /andP [t0 below].
have crosses : exists n, delta n <= t.
  pose n := Num.bound t^-1.
  have inv_t0 : 0 < t^-1 by rewrite invr_gt0.
  have above := @archi_boundP R t^-1 (ltW inv_t0).
  exists n.
  apply: le_trans (reciprocal n) _.
  have bound : t^-1 < n.+1%:R by apply: lt_le_trans above _; rewrite ler_nat leqnSn.
  have positive : 0 < (n.+1%:R:R) by rewrite ltr0n.
  by rewrite -[t]invrK (@lef_pV2 R _ _ positive inv_t0) ltW.
have [n first_crossing minimal] := ex_minnP crosses.
case: n first_crossing minimal=> [|n] first_crossing minimal.
- by move: (lt_le_trans below first_crossing); rewrite ltxx.
- exists n; apply/andP; split; first exact: first_crossing.
  rewrite ltNge; apply/negP=> nt.
  by move: (minimal n nt); rewrite ltnn.
Qed.

End InfiniteExtensionScales.
