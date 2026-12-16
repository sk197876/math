(** Menne (2010), proof of Theorem 2.5(1), pp. 375–376. Over a
    closed domain the multivalued graph is closed. The local slope
    bound then gives the countable covering by closed graph pieces. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals topology lra.
From Federer Require Import MetricProductBackground TopologicalProductMaps.
From Menne2010 Require Import MultiplePoints MatchingMetric SheetSeparation
  MultiplicityUpperSemicontinuity SmallSheetPieces.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ClosedMultipleGraph.
Variables (R : realType) (X V : metricType R) (Q : nat).
Local Notation M := (menne_multiple_point_space V Q).
Local Notation P := [the metricType R of metric_product X V].
Variables (D : set X) (f : X -> M) (L : R).
Hypothesis closed_D : closed D.
Hypothesis nonnegative_L : 0 <= L.
Hypothesis bound_f : forall x y, D x -> D y ->
  menne_matching_distance (f x) (f y) <= L * mdist x y.

Lemma menne_closed_domain_multiplicity_superlevel (k : nat) :
  closed [set a : P | D a.1 /\ (k <= menne_multiplicity (f a.1) a.2)%N].
Proof.
set E := [set a : P | _].
suffices complement_open : open (~` E).
  by have := open_closedC complement_open; rewrite setCK.
rewrite openE=> a ha.
case: (pselect (D a.1))=> domain_a.
- have [r hr upper] := menne_multiplicity_local_upper (f a.1) a.2.
  have denom : 0 < 1 + L by rewrite ltr_pwDl.
  pose d := r / (1 + L).
  have hd : 0 < d by rewrite /d divr_gt0.
  have dr : d <= r.
    rewrite /d ler_pdivrMr // mulrDr mulr1 lerDl.
    exact: mulr_ge0 (ltW hr) nonnegative_L.
  apply: (metricType_numDomainType.nbhs_mdistP a _).2.
  exists d=> // b near_ab [domain_b multiplicity_b].
  change (is_true (mdist a b < d)) in near_ab.
  have /andP [near1 near2] : (mdist a.1 b.1 < d) && (mdist a.2 b.2 < d).
    by move: near_ab; rewrite metric_product_distanceE gt_max.
  have near_f : menne_matching_distance (f a.1) (f b.1) < r.
    apply: le_lt_trans (@bound_f a.1 b.1 domain_a domain_b) _.
    apply: (le_lt_trans (_ : L * mdist a.1 b.1 <= (1 + L) * mdist a.1 b.1)).
      by apply: ler_wpM2r; rewrite ?mdist_ge0 ?lerDr.
    by rewrite mulrC -ltr_pdivlMr.
  apply: ha; split=> //.
  exact: leq_trans multiplicity_b (upper (f b.1) b.2 near_f (lt_le_trans near2 dr)).
- have outside_open : open ((@fst X V) @^-1` (~` D)).
    apply: open_comp; last exact: closed_openC closed_D.
    by move=> b _; exact: first_projection_continuous.
  have h := outside_open a domain_a.
  by apply: filterS h=> b outside [inside _]; apply: outside.
Qed.

Lemma menne_qvalued_closed_graph :
  closed (menne_qvalued_graph D f : set P).
Proof. exact: menne_closed_domain_multiplicity_superlevel 1%N. Qed.

Theorem menne_closed_domain_sheet_cover :
  (exists DX : set X, countable DX /\ dense DX) ->
  (exists DV : set V, countable DV /\ dense DV) ->
  exists H : nat -> nat -> set P,
    (forall j k, closed (H j k) /\ H j k `<=` menne_qvalued_graph D f /\
      forall z w, H j k z -> H j k w -> mdist z.2 w.2 <= L * mdist z.1 w.1) /\
    menne_qvalued_graph D f = \bigcup_j \bigcup_k H j k.
Proof.
move=> sep_X sep_V.
apply: (@menne_closed_small_sheet_pieces R X V
  (menne_qvalued_graph D f) L nonnegative_L sep_X sep_V menne_qvalued_closed_graph).
move=> [z x] h.
have [r hr slope] := @menne_qvalued_graph_local_slope R V Q X D f L
  bound_f z x h.
exists r=> // [[w y]] hw near.
have /andP [_ close_y] : (mdist z w < r) && (mdist x y < r).
  by move: near; rewrite metric_product_distanceE gt_max.
exact: slope w y hw close_y.
Qed.

End ClosedMultipleGraph.
