(** Federer (1969), 4.2.17, pp. 414–415, and 4.2.26, p. 432.
    A finite cover criterion for total boundedness in the
    actual metric, and the compactness consequence with the
    closedness hypothesis left explicit. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology.
From Federer Require Import FlatCompactnessFilters CompleteMetricUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuCompactnessFiniteNets.
Variable R : realType.
Variable M : metricType R.
Variable A : set M.

(** Source for [nu_compactness_finite_net]:
    a set in the metric of Federer 4.2.17, p. 414, has a
    finite cover by balls of a given radius when it has no
    sequence separated by that radius. This is used in
    the modular compactness variant of 4.2.26, p. 432. *)
Lemma nu_compactness_finite_net (e : R) :
  (forall z : nat -> M, (forall i, A (z i)) ->
    exists i j, (i < j)%N /\ mdist (z i) (z j) < e) ->
  exists s : seq M, forall x, A x ->
    exists y, y \in s /\ mdist x y < e.
Proof.
move=> hPairs.
case: (pselect (exists s : seq M, forall x, A x ->
    exists y, y \in s /\ mdist x y < e)) => // hNo.
exfalso.
have hNext (s : seq M) :
    exists x, A x /\ forall y, y \in s -> ~ (mdist x y < e).
  apply: contrapT=> hNone; apply: hNo.
  exists s=> x hx; apply: contrapT=> hFail; apply: hNone.
  exists x; split=> // y hy hxy.
  by apply: hFail; exists y.
have [next hNew] := choice hNext.
pose prefix i := iter i (fun s => rcons s (next s)) [::].
pose u i := next (prefix i).
have hSucc i : prefix i.+1 = rcons (prefix i) (u i) by [].
have hMem j i : (i < j)%N -> u i \in prefix j.
  elim: j i=> [|j ih] i hi; first by move: hi; rewrite ltn0.
  rewrite hSucc mem_rcons in_cons.
  case: (ltnP i j) => [hij|hji]; first by rewrite (ih i hij) orbT.
  have eij : i = j by apply/eqP; rewrite eqn_leq hji -ltnS hi.
  by rewrite eij eqxx.
have [i [j [hij hNear]]] := hPairs u (fun k => (hNew (prefix k)).1).
apply: ((hNew (prefix j)).2 (u i) (hMem j i hij)).
by rewrite metric_sym.
Qed.

(** Source for [nu_compactness_of_closed_finite_nets]:
    Federer 4.2.17, p. 414, completeness and total
    boundedness imply compactness. The closedness of the
    bounded integral class in 4.2.26, p. 432 is supplied
    separately using (4.2.16)^nu. *)
Lemma nu_compactness_of_closed_finite_nets :
  is_complete_metric_space M ->
  (forall p : M,
    (forall e : R, 0 < e -> exists a, A a /\ mdist p a < e) -> A p) ->
  (forall e : R, 0 < e -> exists s : seq M, forall x, A x ->
    exists y, y \in s /\ mdist x y < e) ->
  compact A.
Proof.
move=> hComplete hClosed hNets.
apply: (metric_ultrafilter_cauchy_compact hComplete hClosed).
move=> F hU hFA e he.
have hProper : ProperFilter F := @ultra_proper M F hU.
have hOne (s : seq M) (B : set M) : F B ->
    (forall x, B x -> exists y, y \in s /\ mdist x y < e) ->
    exists y, F (ball y e).
  elim: s B => [|y s ih] B hFB hCover.
    have [x hx] := filter_ex hFB.
    by have [z [hz _]] := hCover x hx; move: hz; rewrite in_nil.
  case: (in_ultra_setVsetC (ball y e) hU) => hBall; first by exists y.
  pose B' := B `&` ~` ball y e.
  apply: (ih B' (filterI hFB hBall)) => x [hx hNot].
  have [z [hz hNear]] := hCover x hx.
  move: hz; rewrite in_cons; case/orP=> [/eqP eZ|hz]; last by exists z.
  exfalso; apply: hNot.
  rewrite eZ in hNear.
  rewrite ballEmdist.
  change (is_true (mdist y x < e)).
  by rewrite metric_sym.
have [s hS] := hNets e he.
exact: (hOne s A hFA hS).
Qed.
End NuCompactnessFiniteNets.
