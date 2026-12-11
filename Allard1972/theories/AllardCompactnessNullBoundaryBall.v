(** Allard (1972), proof of 6.4, p. 458.
    For the local version, take a compact comparison ball with
    zero limiting mass on its boundary. Only countably many
    concentric spheres can have positive mass inside a ball of
    finite mass, by Federer 2.1.6(2). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  cardinality reals ereal topology normedtype lra.
From Federer Require Import MetricClosedBalls CoveringFamilyUP MeasureUP MeasureBasic MeasureAlmostBasic MeasureDisjointSupport
  BorelRegularMeasureUP TopologicalBorel LebesgueScalarMeasure EuclideanLebesgueBoxes.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NullBoundaryBall.
Variables (R : realType) (X : metricType R) (mu : set X -> \bar R) (a : X) (D : R).
Local Notation C := (@metric_closed_ball R X a).
Local Notation B := (@metric_open_ball R X a).
Local Notation S t := [set x : X | mdist a x = t].
Local Notation Leb := (@lebesgue_scalar_measure R).

Theorem allard_6_4_null_boundary_ball :
  is_measure mu -> is_borel_regular_measure mu -> 0 < D -> (mu (C D) < +oo)%E ->
  exists r, D/2 < r < D /\ mu (C r `\` interior (C r)) = 0%E.
Proof.
move=> measure_mu regular_mu D0 finite.
pose I : set R := `]D/2,D[%classic.
pose exceptions := I `&` [set t : R | (0 < mu (S t))%E].
have countable_exceptions : countable exceptions.
  apply: (@measure_disjoint_positive_countable R X R mu measure_mu (C D) I
    (fun t => S t) finite).
  - move=> t /andP [_ tD] x equal.
    change (mdist a x <= D); by rewrite equal ltW.
  - move=> t _; apply: (borel_regular_borel_measurable measure_mu regular_mu).
    apply: closed_borel_set; have -> : S t = C t `\` B t.
      apply/seteqP; split=> x.
      - move=> equal; change (mdist a x <= t /\ ~ (mdist a x < t)); by rewrite equal lexx ltxx.
      - move=> [bound not_small]; apply/eqP; rewrite eq_le bound leNgt; exact/negP.
    have closed_ball := @metric_closed_ball_closed R X a t.
    have closed_compl : closed (~` B t) := open_closedC (@metric_open_ball_open R X a t).
    exact: (@closedI X (C t) (~` B t) closed_ball closed_compl).
  - move=> i j _ _ unequal; apply/seteqP; split=> x // [xi xj].
    by exfalso; apply: unequal; rewrite -xi -xj.
have null : Leb exceptions = 0%E.
  have -> : exceptions = \bigcup_(t in exceptions) [set t].
    by apply/seteqP; split=> t; [move=> ex_t; exists t | move=> [x ex_x ->]].
  exact: (measure_null_countable_union (@lebesgue_scalar_is_measure R)
    countable_exceptions (fun t _ => lebesgue_scalar_singleton t)).
have half : D/2 < D by rewrite ltr_pdivrMr ?ltr0n // -{1}(mulr1 D) ltr_pM2l ?ltr1n.
have positive : (0 < Leb I)%E by rewrite /I lebesgue_scalar_open_interval ?ltW // lte_fin subr_gt0.
have [r [in_I outside]] : exists r, I r /\ ~ exceptions r.
  apply: contrapT=> none.
  have sub : I `<=` exceptions.
    by move=> t It; apply: contrapT=> outside; apply: none; exists t.
  have bound := @measure_mono R R Leb (@lebesgue_scalar_is_measure R) I exceptions sub.
  by rewrite null leNgt positive in bound.
have sphere_zero : mu (S r) = 0%E.
  apply/le_anti/andP; split; last exact: measure_nonnegative.
  rewrite leNgt; apply/negP=> positive_r; apply: outside; by split.
exists r; split; first exact: in_I.
apply: (measure_null_subset measure_mu _ sphere_zero)=> x [inside not_int].
apply/eqP; rewrite eq_le inside leNgt; apply/negP=> strict; apply: not_int.
have near_x := open_nbhs_nbhs (conj (metric_open_ball_open a r) strict).
exact: (filterS (fun y hy => ltW hy) near_x).
Qed.

End NullBoundaryBall.
