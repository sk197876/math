(** Federer (1969), 5.2.2, p. 533. Bounded derivative
    values at each selected point have convergent subsequences. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology.
From Federer Require Import CauchyIndexSelectionLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [compact_metric_sequence_subsequence]: general topology
    for the derivative subsequence in Federer 5.2.2, p. 533.
    At every stage choose a later term in a smaller neighbourhood
    of a cluster point. *)
Theorem compact_metric_sequence_subsequence (R : realType) (Y : metricType R)
    (K : set Y) (u : nat -> Y) :
  compact K -> (forall n, K (u n)) ->
  exists (s : nat -> nat) (y : Y),
    (forall i, (s i < s i.+1)%N) /\ (fun i => u (s i)) @ \oo --> y.
Proof.
move=> hK hu.
pose F : set_system Y := u @ eventually.
have hF : ProperFilter F by exact: fmap_proper_filter.
have hFK : F K by exists 0%N=> // n _; exact: hu n.
have [y [hy hCluster]] := hK F hF hFK.
have hNear (i N : nat) :
    exists j, (N <= j)%N /\ mdist y (u j) < (i.+1%:R : R)^-1.
  have hTail : F [set v | exists j, (N <= j)%N /\ v = u j].
    exists N=> // j hj; exists j; by split.
  have hBall : nbhs y [set v | mdist y v < (i.+1%:R : R)^-1].
    have hPos : 0 < (i.+1%:R : R)^-1 by rewrite invr_gt0 ltr0n.
    rewrite -ballEmdist.
    exact: (@nbhsx_ballx R Y y _ hPos).
  have [v [[j [hj ->]] hv]] := hCluster _ _ hTail hBall.
  by exists j.
have [pick hpick] := choice (fun p : nat * nat => hNear p.1 p.2).
pose s := fix s i := match i with
  | O => pick (0%N, 0%N)
  | k.+1 => pick (k.+1, (s k).+1)
  end.
exists s, y; split.
  move=> i; exact: (hpick (i.+1, (s i).+1)).1.
have hs i : mdist y (u (s i)) < (i.+1%:R : R)^-1.
  case: i=> [|i]; [exact: (hpick (0%N, 0%N)).2|exact: (hpick (i.+1, (s i).+1)).2].
move=> W hW.
have [e he hBall] := proj1 (metricType_numDomainType.nbhs_mdistP y W) hW.
pose N := Num.bound e^-1.
have hInv : 0 < e^-1 by rewrite invr_gt0.
have hN : e^-1 < (N%:R : R) := archi_boundP (ltW hInv).
exists N=> // i hi.
apply: hBall.
apply: lt_trans (hs i) _.
have hlt : e^-1 < (i.+1%:R : R).
  apply: lt_le_trans hN _.
  by rewrite ler_nat; exact: leqW hi.
have hi0 : 0 < (i.+1%:R : R) by rewrite ltr0n.
rewrite -div1r ltr_pdivrMr //.
move: hlt; by rewrite -div1r ltr_pdivrMr // mulrC.
Qed.
