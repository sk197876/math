(** Federer (1969), 4.5.9(16),(17), p. 490. A scalar Lebesgue
    conull family of good levels has a countable dense subfamily. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal.
From Federer Require Import MeasureAlmostUP MeasureAlmostPositiveWitness
  EuclideanLebesgueBoxes LebesgueScalarMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_core_dense_good_levels]: select one point
    from each rational open interval in the conull good family,
    as in Federer 4.5.9(16),(17), p. 490. *)
Lemma subgraph_core_dense_good_levels (R : realType) (G : set R) :
  measure_almost_everywhere (@lebesgue_scalar_measure R) G ->
  exists B : set R, [ /\ countable B, B `<=` G &
    forall a b : R, a < b -> exists s : R, B s /\ a < s < b ].
Proof.
move=> hG.
pose I := [set k : (rat * rat)%type | k.1 < k.2].
have hPick (k : (rat * rat)%type) : exists s : R, I k ->
    G s /\ (ratr k.1 : R) < s < (ratr k.2 : R).
  case: (pselect (I k)) => hk; last by exists 0.
  have hr : (ratr k.1 : R) < ratr k.2.
    by rewrite ltr_rat.
  have hM : @lebesgue_scalar_measure R `](ratr k.1 : R), ratr k.2[ <> 0%E.
    rewrite lebesgue_scalar_open_interval ?ltW //.
    move=> hzero.
    have hp : (0 < ((ratr k.2 : R) - ratr k.1)%:E)%E.
      by rewrite lte_fin subr_gt0.
    by rewrite hzero ltxx in hp.
  have [s [hs hGood]] := measure_almost_positive_set_witness
    (lebesgue_scalar_is_measure R) hM hG.
  exists s => _; split; first exact hGood.
  exact hs.
have [s hs] := choice hPick.
exists (s @` I); constructor.
- exact: sub_countable (card_image_le s I) (countableP I).
- by move=> x [k hk <-]; exact (hs k hk).1.
move=> a b hab.
have [q hq] := rat_in_itvoo hab.
have /andP [haq hqb] : a < (ratr q : R) < b.
  by move: hq; rewrite interval.in_itv.
have [r hr] := rat_in_itvoo hqb.
have /andP [hqr hrb] : (ratr q : R) < ratr r < b.
  by move: hr; rewrite interval.in_itv.
have hk : I (q,r) by move: hqr; rewrite ltr_rat.
have [_ /andP [hqs hsr]] := hs (q,r) hk.
exists (s (q,r)); split; first by exists (q,r).
by apply/andP; split; [exact: lt_trans haq hqs|exact: lt_trans hsr hrb].
Qed.
