(** Federer (1969), 4.5.9(2), p. 487: supporting lemma for the proof of
    (2).  Federer notes that lambda(x) >= t if and only if
      lim_(j -> oo) j^n L^n[B(x, 1/j) cap {z : f(z) < t - 1/i}] = 0
    for every positive integer i, a density zero condition.  Here it is
    shown that, for every subset A of R^n, the set of points at which A
    has L^n density zero (2.9.12, p. 158, closed balls centred at x) is
    a Borel set: by the library's countable form of the density zero
    condition (used for 3.1.3, p. 213) it is a countable intersection of
    countable unions of closed sets.  Supplied proof detail. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From mathcomp Require Import ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanLebesgueDimensions CenteredBallRelations
  PartialFunctionUP MeasureUP MeasureBasic MeasureSetDensity
  MetricClosedBalls EuclideanBallVolume TopologicalBorel
  EuclideanSectionDensityMeasurable.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphCurrentZeroDensity.
Variable R : realType.
Variable n : nat.
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation V := (@centered_closed_ball_relation R [the metricType R of Z]).
Local Notation alpha := (euclidean_unit_ball_volume R n).

(** Source for [subgraph_current_ball_bound_set]: the sets used to
    express "lim j^n L^n[B(x, 1/j) cap A] = 0" in the proof of Federer
    4.5.9(2), p. 487: all a with L^n(A cap B(a, r)) <= c s^n whenever
    0 < r < s < d.  Definition (supplied proof detail). *)
Definition subgraph_current_ball_bound_set (A : set Z) (c d : R) : set Z :=
  [set a | forall r s : R, 0 < r -> r < s -> s < d ->
    (Leb (A `&` metric_closed_ball a r) <= (c * s ^+ n)%:E)%E].

(** Source for [subgraph_current_ball_bound_closed]: the sets of
    [subgraph_current_ball_bound_set] are closed, so that the density
    zero locus in the proof of Federer 4.5.9(2), p. 487, is Borel.  If
    L^n(A cap B(a, r)) > c s^n and mdist a b < (s - r)/2, then B(a, r)
    is contained in B(b, (r + s)/2).  Supplied proof detail. *)
Lemma subgraph_current_ball_bound_closed (A : set Z) (c d : R) :
  closed (subgraph_current_ball_bound_set A c d).
Proof.
have ho : open (~` subgraph_current_ball_bound_set A c d).
  rewrite openE=> a /= ha.
  have [r [s [hr [hrs [hsd hlt]]]]] : exists r s : R, 0 < r /\ r < s /\
      s < d /\ ~ (Leb (A `&` metric_closed_ball a r) <= (c * s ^+ n)%:E)%E.
    apply: contrapT=> hno; apply: ha=> r s hr hrs hsd.
    by apply: contrapT=> hle; apply: hno; exists r, s.
  apply: (proj2 (metricType_numDomainType.nbhs_mdistP a _)).
  exists ((s - r) / 2); first by rewrite /= divr_gt0 // subr_gt0.
  move=> b hab hb; apply: hlt.
  have hrt : r < (r + s) / 2 by lra.
  have hts : (r + s) / 2 < s by lra.
  apply: le_trans (hb _ _ (lt_trans hr hrt) hts hsd).
  apply: (measure_mono (euclidean_lebesgue_is_measure R n)).
  move=> z [hz hzr]; split=> //; rewrite /metric_closed_ball /=.
  apply: le_trans (metric_triangle b a z) _.
  rewrite (metric_sym b a); move: hzr; rewrite /metric_closed_ball /=.
  move: hab=> /= hab hzr; lra.
have hc := open_closedC ho; by rewrite setCK in hc.
Qed.

(** Source for [subgraph_current_zero_density_bounds]: countable form
    of the density zero condition in the proof of Federer 4.5.9(2),
    p. 487 (Federer: "lim j^n L^n[B(x, 1/j) cap ...] = 0").  It is
    derived from the library's form for 3.1.3, p. 213, comparing the
    radii r and s = 2r.  Supplied proof detail. *)
Lemma subgraph_current_zero_density_bounds (A : set Z) (a : Z) :
  partial_function_graph (measure_set_density Leb V A) a 0%E <->
  forall i : nat, exists j : nat, subgraph_current_ball_bound_set A
    ((i.+1%:R)^-1 * alpha) (j.+1%:R)^-1 a.
Proof.
have hal : 0 < alpha := (euclidean_unit_ball_volumeE R n).2.
rewrite euclidean_zero_density_countable_ball_bounds; split.
- move=> h i; have [j hj] := h i; exists j=> r s hr hrs hsd.
  apply: le_trans (hj r hr (lt_trans hrs hsd)) _; rewrite lee_fin.
  apply: ler_wpM2l; first by rewrite mulr_ge0 ?invr_ge0 // ltW.
  apply: lerXn2r; rewrite ?nnegrE; [exact: ltW|exact: ltW (lt_trans hr hrs)|].
  exact: ltW.
move=> h i.
have hk : (0 < 2 ^ n * i.+1)%N by rewrite muln_gt0 expn_gt0.
have [j hj] := h (2 ^ n * i.+1).-1; exists (2 * j).+1=> r hr hrj.
have h2j : (((2 * j).+2%:R : R)^-1 * 2 = (j.+1%:R)^-1).
  have -> : (2 * j).+2 = (2 * j.+1)%N by rewrite mulnS add2n.
  rewrite natrM invfM mulrAC mulVf ?mul1r //.
  by rewrite pnatr_eq0.
have hlt : r < 2 * r by lra.
have hsd : 2 * r < (j.+1%:R)^-1.
  by rewrite -h2j [_ * 2]mulrC ltr_pM2l.
apply: le_trans (hj r (2 * r) hr hlt hsd) _; rewrite lee_fin.
rewrite prednK // le_eqVlt; apply/orP; left; apply/eqP.
rewrite natrM natrX exprMn invfM; field.
by rewrite addrC natr1 pnatr_eq0 /= expf_neq0 // pnatr_eq0.
Qed.

(** Source for [subgraph_current_zero_density_borel]: in the proof of
    Federer 4.5.9(2), p. 487, the locus where a set A has L^n density
    zero is a Borel set; it is the intersection over i of the unions
    over j of the closed sets [subgraph_current_ball_bound_set].
    Supplied proof detail. *)
Lemma subgraph_current_zero_density_borel (A : set Z) :
  borel_set [set a : Z |
    partial_function_graph (measure_set_density Leb V A) a 0%E].
Proof.
have -> : [set a : Z |
    partial_function_graph (measure_set_density Leb V A) a 0%E] =
  \bigcap_(i in [set: nat]) \bigcup_(j in [set: nat])
    subgraph_current_ball_bound_set A ((i.+1%:R)^-1 * alpha)
      (j.+1%:R)^-1.
  apply/seteqP; split=> a /=.
  - by move/subgraph_current_zero_density_bounds=> h i _; have [j hj] := h i;
      exists j.
  - move=> h; apply/subgraph_current_zero_density_bounds=> i.
    by have [j _ hj] := h i I; exists j.
apply: borel_set_countable_intersection; [exact: countableP|by exists 0|].
move=> i _; apply: borel_set_countable_union; first exact: countableP.
move=> j _; apply: closed_borel_set; exact: subgraph_current_ball_bound_closed.
Qed.

End SubgraphCurrentZeroDensity.
