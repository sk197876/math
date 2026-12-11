(** Federer (1969), 5.2.2, p. 533. A common modulus and
    compact pointwise ranges yield a locally uniform
    subsequence on an open Euclidean domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  cardinality reals topology.
From Federer Require Import MetricClosedBalls
  CountableBorelApproximationConstruction
  EllipticCompactSubsequence DiagonalSubsequence EllipticEquicontinuity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_dense_sample]: supporting countable-point
    reduction in Federer 5.2.2, p. 533. An open subset of a
    separable metric space has a countable dense sample. The
    sample may include points outside the domain, which are ignored. *)
Lemma elliptic_dense_sample (R : realType) (X : metricType R)
    (U D : set X) (x0 : X) :
  open U -> countable D -> dense D ->
  exists p : nat -> X, forall x, U x -> forall d : R, 0 < d ->
    exists j, U (p j) /\ mdist x (p j) < d.
Proof.
move=> hU hD hDense.
have [z [[] hz]] := hDense setT (ex_intro _ x0 Logic.I) openT.
have [p hp] := countable_nonempty_point_enumeration hD (ex_intro _ z hz).
exists p=> x hx d hd.
pose V := U `&` [set y | mdist x y < d].
have hVopen : open V := openI hU (metric_open_ball_open x d).
have hVx : V x.
  split; first exact: hx.
  change (mdist x x < d); by rewrite mdistxx.
have [y [[hyU hy] hyD]] := hDense V (ex_intro _ x hVx) hVopen.
have [j _ hj] : (p @` setT) y by rewrite hp.
exists j; by rewrite hj.
Qed.

(** Source for [elliptic_compact_field_subsequence]: supporting
    compactness step in Federer 5.2.2, p. 533. The
    pointwise compact sets may vary with the point. *)
Theorem elliptic_compact_field_subsequence (R : realType) (X Y : metricType R)
    (U : set X) (f : nat -> X -> Y) (p : nat -> X) :
  elliptic_uniform_modulus U f ->
  (forall x, U x -> forall d : R, 0 < d ->
    exists j, U (p j) /\ mdist x (p j) < d) ->
  (forall x, U x -> exists K : set Y, compact K /\ forall i, K (f i x)) ->
  exists (s : nat -> nat) (g : X -> Y),
    (forall i, (s i < s i.+1)%N) /\
    (forall x, U x -> (fun i => f (s i) x) @ \oo --> g x) /\
    forall K, compact K -> K `<=` U -> forall e : R, 0 < e ->
      eventually [set i | forall x, K x -> mdist (g x) (f (s i) x) < e].
Proof.
move=> hMod hDense hCompact.
pose u (j i : nat) := if pselect (U (p j)) then f i (p j) else f 0%N (p j).
have hChoose j (s : nat -> nat) (hInc : forall i, (s i < s i.+1)%N) :
    exists v : (nat -> nat) * Y, (forall i, (v.1 i < v.1 i.+1)%N) /\
      (fun i => u j (s (v.1 i))) @ \oo --> v.2.
  have hK : exists K : set Y, compact K /\ forall i, K (u j (s i)).
    rewrite /u; case: (pselect (U (p j)))=> hj.
    - have [K [hKC hKF]] := hCompact (p j) hj.
      exists K; split=> // i; exact: hKF.
    - exists [set f 0%N (p j)]; split; first exact: compact_set1.
      by move=> i.
  have [K [hKC hKU]] := hK.
  have [t [a [hIncT hCvg]]] := @compact_metric_sequence_subsequence R Y K
    (fun i => u j (s i)) hKC hKU.
  by exists (t,a).
have [s [hInc [a hCvg]]] := @diagonal_subsequence_limit Y u hChoose.
pose ff i x := f (s i) x.
have hModF : elliptic_uniform_modulus U ff.
  move=> x hx e he; have [d [hd hD]] := hMod x hx e he.
  exists d; split=> // i; exact: hD.
have hSample j : U (p j) -> exists y : Y, (fun i => ff i (p j)) @ \oo --> y.
  move=> hj; exists (a j); move: (hCvg j).
  rewrite /u; case: (pselect (U (p j)))=> // hnot; exact: False_rect _ (hnot hj).
have hCompactF x (hx : U x) : exists K : set Y, compact K /\ forall i, K (ff i x).
  have [K [hKC hKF]] := hCompact x hx.
  exists K; split=> // i; exact: hKF.
have [g hG] := elliptic_equicontinuous_pointwise_limit hCompactF hModF hDense hSample.
exists s,g; split=> //; split=> //.
exact: (elliptic_equicontinuous_compact_limit hModF hG).
Qed.
