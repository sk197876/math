(** OpenAI (2026), Proposition 4.3. The data carried
    by a node of the induction. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm MetricClosedBalls MeasureUP MeasureBasic RealExponentialUP
  RealExponentialSealed RealExponentialLaws RealPower.
From OpenAI2026aer Require Import ListMatching SeparationChain
  SeparationDepth SeparationEnvelope SeparationPrice SeparationFloor
  InwardSignedWeight.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationLineage.
Variables (R : realType) (n j q : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation listQ := ('I_q -> R_n R j)%type.
Local Notation cb := (@metric_closed_ball R V).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation test := (@aer_inward_signed_weight R V).
Variables (Z : set X) (tau : set X -> \bar R) (a D J b T f : R)
  (maj : X -> R -> listQ -> Prop) (u : listQ).
Local Notation env := (@aer_separation_envelope R J T).
Local Notation rb := (@aer_separation_bottom R b T).
Local Notation d := (E (-T)).
Local Notation mass x r := ((a%:E * tau (cb x (4*r)%R))%E).
Local Notation budget := (fun x r => fine (mass x r)+d*r^+n).
(** Source for [aer_separation_node]: blueprint
    eq:ct:node-hypotheses. The predicate maj refers to the
    majority on the ball of one sixteenth the radius. The
    tolerance f is the allowed motion in one generation. *)
Definition aer_separation_node (i : nat) (x : X) (r : R) :=
  [ /\ 0 < r <= 1, rb/T^+2 <= r, cb x (4*r) `<=` Z,
    (mass x r <= (D*r^+n*env (2*i) r)%:E)%E &
    exists v : listQ, maj x r v /\ aer_matches v u (i.+1%:R*f) ].
Local Notation node := aer_separation_node.

(** Source for [aer_separation_initial]: blueprint
    eq:ct:node-hypotheses and eq:ct:separated-estimate.
    At radius one the prescribed list is its own match. *)
Lemma aer_separation_initial (x : X) :
  is_measure tau -> 0 <= a -> 1 <= D -> 0 <= J -> 1 <= T -> 0 <= f -> rb/T^+2 <= 1 ->
  cb x 4 `<=` Z -> (mass x 1 <= d%:E)%E -> maj x 1 u ->
  node 0 x 1 /\ budget x 1 <= 2*d.
Proof.
move=> mt an d1 jn t1 fn low room cap chosen.
have tp := lt_le_trans ltr01 t1.
have ln : 0 <= L T by rewrite -real_logarithm_one real_logarithm_order // ltr01.
have bound : d <= env 0 1.
  rewrite /env real_logarithm_one mulr0 subr0 real_exponential_order.
  by rewrite -{1}(add0r (-T)) lerD2r mulr_ge0 // mulr_ge0 ?ler0n.
have cost := le_trans bound (ler_peMl (ltW (real_exponential_positive laws _)) d1).
split.
- split=> //.
  + by rewrite ltr01 lexx.
  + by rewrite mulr1.
  + by apply: (le_trans cap); rewrite lee_fin expr1n mulr1 muln0.
  + exists u; split=> //; rewrite mul1r.
    exact (aer_matches_mono (aer_matches_refl u) fn).
have nn : (0 <= mass x 1)%E.
  by apply: mule_ge0 (measure_nonnegative mt _); rewrite lee_fin.
have fin : mass x 1 \is a fin_num.
  by rewrite (ge0_fin_numE nn); exact (le_lt_trans cap (ltry _)).
have le : fine (mass x 1) <= d by rewrite -lee_fin (fineK fin).
by rewrite expr1n [d*1]mulr1 [2*d]mulrC mulr_natr mulr2n lerD2r.
Qed.

(** Source for [aer_separation_descendant]: blueprint
    eq:ct:node-hypotheses and eq:ct:motion-budget. The
    increment is charged once regardless of the number
    of intermediate configurations used to compare the
    lists on the two balls. *)
Lemma aer_separation_descendant (i : nat) (x y : X) (r s : R) :
  node i x r -> mdist x y <= 2*r -> 0 < s -> 2*s <= r ->
  rb/T^+2 <= s ->
  (mass y s <= (D*s^+n*env ((2*i)%N).+2 s)%:E)%E ->
  (forall v, maj x r v -> exists w, maj y s w /\ aer_matches w v f) ->
  node i.+1 y s.
Proof.
move=> [/andP[rp r1] _ room _ [v [old prev]]] near sp sr low cap next.
have [w [local0 gap]] := next v old.
have s1 : s <= 1 by lra.
split=> //.
- by rewrite sp s1.
- move=> z hz; apply: room; apply: (le_trans (metric_triangle x y z)).
  by apply: (le_trans (lerD near hz)); lra.
- by rewrite mulnS add2n.
exists w; split=> //.
exact (aer_majority_next gap (lexx _) prev).
Qed.
End SeparationLineage.
