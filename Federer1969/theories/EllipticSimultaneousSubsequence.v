(** Federer (1969), 5.2.2, p. 533. Extract the
    derivative subsequence first and then a subsequence
    of the scalar functions. Both limits are uniform on
    compact subsets of the original open set. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals topology.
From Federer Require Import EllipticEquicontinuity EllipticCompactFieldLimit
  EllipticDistributionLimitUP MeasureConvergenceSubsequenceLaws CauchyIndexSelectionLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_simultaneous_subsequence]: the two
    consecutive selections in Federer 5.2.2, p. 533.
    The second selection preserves the derivative convergence. *)
Theorem elliptic_simultaneous_subsequence (R : realType) (X Y Z : metricType R)
    (U : set X) (p : nat -> X) (f : nat -> X -> Y) (D : nat -> X -> Z) :
  (forall x, U x -> forall d : R, 0 < d ->
    exists j, U (p j) /\ mdist x (p j) < d) ->
  elliptic_uniform_modulus U f -> elliptic_uniform_modulus U D ->
  (forall x, U x -> exists K : set Y, compact K /\ forall i, K (f i x)) ->
  (forall x, U x -> exists K : set Z, compact K /\ forall i, K (D i x)) ->
  exists (s : nat -> nat) (g : X -> Y) (L : X -> Z),
    (forall i, (s i < s i.+1)%N) /\
    (forall x, U x ->
      (fun i => f (s i) x) @ \oo --> g x /\
      (fun i => D (s i) x) @ \oo --> L x) /\
    elliptic_compact_uniform_limit_on U (fun i => f (s i)) g /\
    elliptic_compact_uniform_limit_on U (fun i => D (s i)) L.
Proof.
move=> hDense hf hD hfc hDc.
have [s [L [hs [hL hLC]]]] :=
  @elliptic_compact_field_subsequence R X Z U D p hD hDense hDc.
pose F i := f (s i).
have hF : elliptic_uniform_modulus U F.
  move=> x hx e he; have [d [hd hNear]] := hf x hx e he.
  exists d; split=> // i; exact: hNear.
have hFC x : U x -> exists K : set Y, compact K /\ forall i, K (F i x).
  move=> hx; have [K [hK hRange]] := hfc x hx.
  exists K; split=> // i; exact: hRange.
have [t [g [ht [hG hGC]]]] :=
  @elliptic_compact_field_subsequence R X Y U F p hF hDense hFC.
exists (fun i => s (t i)), g, L; split.
  have hmono i j : (i<j)%N -> (s i < s j)%N.
    elim: j i=> [|j ih] i //.
    rewrite ltnS leq_eqVlt=> /orP [/eqP ->|hij]; first exact: hs.
    exact: leq_trans (ih i hij) (ltnW (hs j)).
  move=> i; exact: hmono _ _ (ht i).
split.
  move=> x hx; split; first exact: hG.
  exact: (@strict_subsequence_topological_limit Z (fun i => D (s i) x)
    (L x) t ht (hL x hx)).
split; first exact: hGC.
move=> K hK hKU e he.
have [N _ hN] := hLC K hK hKU e he.
exists N=> // i hi.
exact: (hN (t i) (leq_trans hi (strict_index_sequence_dominates ht i))).
Qed.
