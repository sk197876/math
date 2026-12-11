(** Federer (1969), 4.1.31(2), p. 390:
    the local nonnegative multiplicities agree
    on overlapping orienting patches. Connectedness
    makes that multiplicity constant on the
    whole component. Reuse the preceding
    connected local-constancy law. *)
From mathcomp Require Import all_boot boolp functions classical_sets topology.
From Federer Require Import ConnectedLocalConstancy.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [connected_open_cover_constants]:
    the nonempty relatively open and
    relatively closed union of the
    patches with p=r in 4.1.31(2),
    p. 390. This general topology
    inference imposes no countability or
    path connectedness requirement. The space
    may be the actual point type
    of the original component C. *)
Theorem connected_open_cover_constants (X : topologicalType) (I Y : Type)
    (Q : I -> set X) (p : I -> Y) :
  connected (@setT X) -> (forall i, open (Q i)) ->
  (forall x, exists i, Q i x) ->
  (forall i j x, Q i x -> Q j x -> p i = p j) ->
  forall a b i j, Q i a -> Q j b -> p i = p j.
Proof.
move=> hConnected hOpen hCover hOverlap.
pose select (x : X) : I := projT1 (cid (hCover x)).
have hSelect x : Q (select x) x := projT2 (cid (hCover x)).
pose f (x : X) : Y := p (select x).
have hLocal x : nbhs x [set y | setT y /\ f y = f x].
  have hNear : nbhs x (Q (select x)).
    exact: open_nbhs_nbhs (conj (hOpen (select x)) (hSelect x)).
  apply: (filterS _ hNear) => y hY; split; first by [].
  exact: esym (hOverlap (select x) (select y) y hY (hSelect y)).
have hConstant a b : f b = f a.
  exact: (@connected_local_constancy X Y setT f hConnected
    (fun x _ => hLocal x) a b Logic.I Logic.I).
move=> a b i j hA hB.
have hFA : f a = p i := hOverlap (select a) i a (hSelect a) hA.
have hFB : f b = p j := hOverlap (select b) j b (hSelect b) hB.
by rewrite -hFA -hFB (hConstant a b).
Qed.
