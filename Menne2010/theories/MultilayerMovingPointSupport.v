(** Menne (2010), proof of Lemma 3.12(2), p. 388. The
    positive lower mass about the moving point forces its
    limit to lie in the weight support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals ereal topology
  sequences lra.
From Federer Require Import MetricClosedBalls MeasureUP MeasureBasic MeasureSupport MeasureSupportUP
  MeasureAlmostBasic ExtendedRealOrderTopology.
From Allard Require Import AllardExtendedLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerMovingPointSupport.
Variables (R : realType) (X : metricType R).
Local Notation K x r := (@metric_closed_ball R X x r).
Variables (mu : set X -> \bar R) (mu_ : nat -> set X -> \bar R) (y : X) (y_ : nat -> X).

Theorem menne_3_12_moving_positive_mass_support (r : R) :
  0 < r -> (forall x u, 0 <= u -> compact (K x u)) ->
  is_measure mu -> (forall j, is_measure (mu_ j)) ->
  (forall K', compact K' -> (limn_esup (fun j => mu_ j K') <= mu K')%E) ->
  y_ @ \oo --> y ->
  (forall p, 0 < p < r -> exists m : R, 0 < m /\
    \forall j \near \oo, (m%:E <= mu_ j (K (y_ j) p))%E) ->
  measure_support mu y.
Proof.
move=> r0 compact_ball measure_mu measure_j weak_upper tends lower.
apply: (measure_support_neighborhood_law (measure_support_specification mu) y).2=> G open_G in_G null_G.
have [e e0 inside] := (metricType_numDomainType.nbhs_mdistP y G).1 (open_nbhs_nbhs (conj open_G in_G)).
pose p := Num.min e r/4.
have min0 : 0 < Num.min e r by rewrite lt_min e0 r0.
have p0 : 0 < p by rewrite /p divr_gt0 ?ltr0n.
have small : 2 * p < Num.min e r.
  rewrite /p; lra.
have [p_e p_r] : 2 * p < e /\ 2 * p < r by move: small; rewrite lt_min=> /andP[].
have pr : p < r by lra.
have [m [m0 mass]] := lower p (andb_true_intro (conj p0 pr)).
pose A := K y (2 * p).
have compact_A : compact A by apply: compact_ball; lra.
have A_G : A `<=` G.
  move=> z near; apply: inside.
  exact: le_lt_trans near p_e.
have A_zero := measure_null_subset measure_mu A_G null_G.
have limit_upper := weak_upper A compact_A.
have m_pos : (0 < m%:E)%E.
  change (((0:R)%:E < m%:E)%E); by rewrite lte_fin.
have eventually_small := limn_esup_lt (le_lt_trans limit_upper (ltac:(by rewrite A_zero) : (mu A < m%:E)%E)).
have centre_near : \forall j \near \oo, mdist y (y_ j) < p.
  have near_ball : \forall j \near \oo, ball y p (y_ j) := (cvg_ballP _ _).1 tends p p0.
  have [j0 _ holds] := near_ball.
  exists j0=> // j /holds.
  by rewrite ballEmdist.
have [j [[mass_j small_j] near_j]] := filter_ex (filterI (filterI mass eventually_small) centre_near).
have set_near : K (y_ j) p `<=` A.
  move=> z point; have triangle := metric_triangle y (y_ j) z.
  change (is_true (mdist (y_ j) z <= p)) in point.
  change (is_true (mdist y z <= 2 * p)); lra.
have bound := le_trans mass_j (measure_mono (measure_j j) set_near).
by move: (lt_le_trans small_j bound); rewrite ltxx.
Qed.

End MultilayerMovingPointSupport.
