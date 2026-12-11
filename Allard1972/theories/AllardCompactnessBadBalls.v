(** Allard (1972), proof of Lemma 6.3, pp. 458–459.
    Besicovitch's covering theorem bounds the mass of centres
    with a bad closed ball contained in the large comparison ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricClosedBalls CenteredBallCoverUP DisjointDenseBallFamilies MetricSubsetSeparability
  EuclideanMetricSeparability MeasureUP MeasureBasic MeasureSplit MeasureDisjointSupport
  NonnegativeSum NonnegativeSumScale.
From Allard Require Import AllardBesicovitch AllardBesicovitchMeasures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessBadBalls.
Variables (R : realType) (n : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Ball := (@metric_closed_ball R X).

(** The mass estimate in the first paragraph of the proof of 6.3.
    The comparison measure is the sum of the variation and the tilt
    measures. Positivity on the right selects the same strict bad
    balls that occur in the paper. *)
Theorem allard_6_3_bad_ball_bound :
  exists N : nat, (0 < N)%N /\
  forall (mu psi : set X -> \bar R) (S D : set X) (r gamma : R),
    is_measure mu -> is_measure psi ->
    (forall x t, measure_measurable psi (Ball x t)) -> 0 < r -> 0 < gamma ->
    (forall x, S x -> exists t, 0 < t < r /\ Ball x t `<=` D /\
      (gamma%:E * mu (Ball x t) < psi (Ball x t))%E) ->
    (mu S <= (N%:R/gamma)%:E * psi D)%E.
Proof.
have [N [N0 cover]] := allard_2_7_1 R n.
exists N; split=> // mu psi S D r gamma measure_mu measure_psi measurable_ball r0 gamma0 bad.
pose valid x t := 0 < t < r /\ Ball x t `<=` D /\ (gamma%:E * mu (Ball x t) < psi (Ball x t))%E.
have select x : exists t, S x -> valid x t.
  case: (pselect (S x))=> [hx|outside]; last by exists r; move=> hx; exfalso; exact: outside hx.
  by have [t ht] := bad x hx; exists t.
have [t ball] := choice select.
pose F := [set Ball x (t x) | x in S].
have small_F : is_small_closed_ball_family r F.
  by move=> B [x Sx <-]; exists x, (t x); split=> //; exact: (ball x Sx).1.
have centred : has_small_centered_balls r F S.
  by move=> x Sx; exists (t x); split; [exact: (ball x Sx).1 | exists x].
have [G G_law] := cover S F r r0 small_F centred.
have G_F := finite_ball_cover_members G_law.
have G_disjoint := finite_ball_cover_disjoint G_law.
have [dense_set [dense_count dense_law]] := euclidean_metric_separable R n.
have separable := metric_subset_separable [set: X] (ex_intro _ dense_set (conj dense_count dense_law)).
have count_G (i : 'I_N) : countable (G i).
  apply: (separable_centered_disjoint_balls_countable separable _ (G_disjoint i)).
  move=> B hB; have [x Sx <-] := G_F i B hB.
  exists x, (t x); split=> //; split=> //.
  by have /andP [t0 _] := (ball x Sx).1.
have gamma_inverse0 : 0 <= gamma^-1 by rewrite invr_ge0 ltW.
have bound_i (i : 'I_N) : (mu (\bigcup_(B in G i) B) <= gamma^-1%:E * psi D)%E.
  apply: le_trans (measure_countable_cover measure_mu (count_G i) (@subset_refl _ _)) _.
  have sum_bound : (nonnegative_sum (G i) mu <=
      nonnegative_sum (G i) (fun B => gamma^-1%:E * psi B))%E.
    apply: nonnegative_sum_mono=> B hB; have [x Sx <-] := G_F i B hB.
    exact: ereal_lt_scale_le gamma0 (measure_nonnegative measure_mu _) (ball x Sx).2.2.
  apply: le_trans sum_bound _.
  rewrite (nonnegative_sum_scale gamma_inverse0 (fun B _ => measure_nonnegative measure_psi B)).
  apply: lee_wpmul2l; first by rewrite lee_fin.
  apply: (measure_disjoint_sum_bound (F := id) measure_psi).
  - by move=> B hB; have [x Sx <-] := G_F i B hB; exact: (ball x Sx).2.1.
  - by move=> B hB; have [x Sx <-] := G_F i B hB; apply: measurable_ball.
  - exact: G_disjoint i.
apply: le_trans (measure_mono measure_mu (finite_ball_cover_covers G_law)) _.
apply: le_trans (measure_ord_union_le _ measure_mu) _.
have bound_sum : (\sum_(i < N) mu (\bigcup_(B in G i) B) <=
  \sum_(i < N) (gamma^-1%:E * psi D))%E.
  by apply: lee_sum=> i _; exact: bound_i i.
apply: le_trans bound_sum _.
have rhs0 : (0 <= gamma^-1%:E * psi D)%E.
  by rewrite mule_ge0 ?lee_fin ?measure_nonnegative.
by rewrite ereal_sum_const // EFinM muleA.
Qed.

End CompactnessBadBalls.
