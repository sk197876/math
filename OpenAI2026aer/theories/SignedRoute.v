(** OpenAI (2026), Theorem 3.1. Uniform choice of the curvature coefficient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From OpenAI2026aer Require Import ExcessApplication SignedStep SignedNoContact SignedPacking GridFromPath FluxUniform.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SignedRoute.
Variables (R : realType) (n m : nat) (curved : bool) (j q : nat) (k kappa : R).

Local Notation M := ((2:R)^+m).
Local Notation cost := (M+2* M^+2* k^+2).
Local Notation step := (@aer_signed_step R n m curved j q.+1 k kappa).
Local Notation goal := (@aer_signed_no_contact R n m curved j q.+1 k kappa).

(** Source for [aer_signed_route]: blueprint pk:completion.
    Use the same error exponent in all bands. Both
    the charge for the density split and the charge
    for selecting witnesses are paid by Q0. *)
Theorem aer_signed_route :
    (0 < m <= n)%N -> (2 <= j)%N ->
    0 <= k -> (curved = false -> k = 0) -> step ->
    exists Q0 T, [ /\ 1 <= Q0, cost <= Q0, 1 < T & goal Q0 T ].
Proof.
move=> md jp kn flat [C0 [Qmin [one [min1 proceed]]]].
pose Q0 := Num.max Qmin (Num.max (20* C0) cost).
have /andP[low /andP[fee paid]] :
  (Qmin <= Q0) && ((20* C0 <= Q0) && (cost <= Q0)).
  by have h := lexx Q0; rewrite {1}/Q0 !ge_max in h.
have q1 := le_trans min1 low.
destruct (proceed Q0 low) as [C [c0 [L2 [c [N0 [c1 [cp [l1 [pc build]]]]]]]]].
pose eps := (1:R)/80.
have ep : 0 < eps <= 1/80 := introT andP (conj (divr_gt0 ltr01 (ltr0n R 80)) (lexx _)).
have e1 : 0 < eps <= 1 by rewrite (andP ep).1 /eps ler_pdivrMr ?ltr0n // mul1r ler1n.
destruct (build eps ep) as [t0 [t1 supply]].
destruct (@aer_lemma_6_2 R n m curved j q.+1 (ltn0Sn q) k 10 L2 md jp kn flat
  (lt_le_trans ltr01 l1)) as [k0 law].
destruct (law eps e1) as [b [b1 physical]].
destruct (@aer_grid_from_path_uniform R n m curved j q.+1 k L2 C C0 c0 Q0 k0
  eps b one cp (lt_le_trans ltr01 c1) fee e1 physical) as [b0 [bt route]].
destruct (@aer_signed_packing R n m curved j q k kappa Q0 L2 C C0 c0 c N0 eps b0 t0
  k0 (andP md).1 kn ep q1 route supply) as [T [big done0]].
by exists Q0,T; split.
Qed.
End SignedRoute.
