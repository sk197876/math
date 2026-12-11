(** Federer (1969), 4.2.17, p. 414, general topology used in the proof
    of the compactness theorem: "Since N is a lowersemicontinuous
    function, the set in (1) is F_K complete. ... We will show that these
    sets are totally bounded."  A complete and totally bounded subset of
    a metric space is compact.  The formal criterion
    [metric_ultrafilter_cauchy_compact] uses ultrafilters: a set A of a
    complete metric space is compact if it contains the limit of every
    sequence of its members converging in the metric, and if every
    ultrafilter containing A is a Cauchy filter.  For the totally
    bounded set A every ultrafilter containing A contains, for each
    e > 0, one of finitely many balls of radius e covering A.
    In the proof of 4.2.17 the finitely many balls come from bounded
    real coefficients ("Phi_1 is N compact", p. 415);
    [ultrafilter_finite_bounded_limit] states that the coefficients of
    the members of an ultrafilter converge along the ultrafilter. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology normedtype.
From Federer Require Import CompleteMetricUP EllipticCompactSubsequence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [ultrafilter_real_bounded_limit]: Federer 4.2.17, p. 415,
    "Phi_1 is N compact": supporting lemma; a real function which is
    bounded by B on a member of an ultrafilter F converges along F, since
    the interval [-B, B] is compact. *)
Lemma ultrafilter_real_bounded_limit (R : realType) (T : Type)
    (F : set_system T) (g : T -> R) (B : R) :
  UltraFilter F -> F [set t | `|g t| <= B] ->
  exists p : R, forall eta : R, 0 < eta -> F [set t | `|g t - p| < eta].
Proof.
move=> hU hB.
have hC : compact [set x : R | `|x| <= B].
  have -> : [set x : R | `|x| <= B] = `[- B, B].
    by apply/seteqP; split=> t /=; rewrite in_itv /= ler_norml.
  exact: segment_compact.
have hG : ProperFilter (g @ F) :=
  fmap_proper_filter g (@ultra_proper T F hU).
have [p [_ hp]] := hC _ hG hB.
exists p=> eta heta.
case: (in_ultra_setVsetC [set t | `|g t - p| < eta] hU)=> // hNot.
exfalso.
have hN : nbhs p [set x : R | `|x - p| < eta].
  apply: (filterS _ (nbhsx_ballx p eta heta))=> x.
  by rewrite /ball /= distrC.
have [x [hx1 hx2]] :=
  hp (~` [set x : R | `|x - p| < eta]) [set x : R | `|x - p| < eta] hNot hN.
exact: hx1 hx2.
Qed.

(** Source for [ultrafilter_finite_bounded_limit]: Federer 4.2.17,
    p. 415, "Phi_1 is N compact": supporting lemma; finitely many real
    functions bounded by B on a member of an ultrafilter F converge
    simultaneously along F, coordinate by coordinate. *)
Lemma ultrafilter_finite_bounded_limit (R : realType) (T : Type) (q : nat)
    (F : set_system T) (g : T -> 'I_q -> R) (B : R) :
  UltraFilter F -> F [set t | forall j, `|g t j| <= B] ->
  exists p : 'I_q -> R, forall eta : R, 0 < eta ->
    F [set t | forall j, `|g t j - p j| < eta].
Proof.
move=> hU hB.
have hj j : exists pj : R, forall eta : R, 0 < eta ->
    F [set t | `|g t j - pj| < eta].
  apply: (@ultrafilter_real_bounded_limit R T F (fun t => g t j) B hU).
  by apply: filterS hB=> t ht; exact: ht j.
have [p hp] := choice hj.
exists p=> eta heta.
exact: (@filter_forall T 'I_q (fun j => [set t | `|g t j - p j| < eta]) F
  _ (fun j => hp j eta heta)).
Qed.

(** Source for [metric_ultrafilter_cauchy_compact]: Federer 4.2.17,
    p. 414, "the set in (1) is F_K complete. ... We will show that these
    sets are totally bounded": supporting lemma; in a complete metric
    space a set A which contains the limits of its convergent sequences,
    and on which every ultrafilter containing A is a Cauchy filter, is
    compact. *)
Lemma metric_ultrafilter_cauchy_compact (R : realType) (M : metricType R)
    (A : set M) :
  is_complete_metric_space M ->
  (forall p : M, (forall e : R, 0 < e -> exists a, A a /\ mdist p a < e) ->
    A p) ->
  (forall F : set_system M, UltraFilter F -> F A ->
    forall e : R, 0 < e -> exists x : M, F (ball x e)) ->
  compact A.
Proof.
move=> hComplete hClosed hCauchy.
rewrite compact_ultra=> F hU hFA.
have hP : ProperFilter F := @ultra_proper M F hU.
have hC : cauchy F.
  by apply/(cauchyP F)=> e he; exact: hCauchy F hU hFA e he.
have [p hp] := hComplete F hP hC.
exists p; split=> //.
apply: hClosed=> e he.
have hBall : F (ball p e) := hp _ (nbhsx_ballx p e he).
have [a [ha hpa]] := filter_ex (filterI hFA hBall).
exists a; split=> //.
by move: hpa; rewrite ballEmdist.
Qed.

(** Source for [metric_compact_sequence_member]: Federer 4.2.17, p. 414,
    the compactness asserted in (1) and (2), in sequential form:
    supporting lemma; a sequence in a compact set A of a metric space
    has a subsequence converging to a member of A, provided that A
    contains the limits of its convergent sequences. *)
Lemma metric_compact_sequence_member (R : realType) (M : metricType R)
    (A : set M) (u : nat -> M) :
  compact A -> (forall i, A (u i)) ->
  exists (s : nat -> nat) (y : M),
    [/\ (forall i, (s i < s i.+1)%N), A y &
      (fun i => u (s i)) @ \oo --> y].
Proof.
move=> hA hu.
have [s [y [hs hy]]] := compact_metric_sequence_subsequence hA hu.
exists s, y; split=> //.
have hC : closed A := compact_closed (@metric_hausdorff R M) hA.
have hEv : \forall i \near \oo, A (u (s i)) by apply: nearW=> i; exact: hu.
exact: (@closed_cvg nat M \oo _ (fun i => u (s i)) A hC hEv y hy).
Qed.
