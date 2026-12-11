(** Federer (1969), 4.5.9, proof of (1), p. 486: for a locally
    Lipschitzian f : R^n -> R, lambda = mu = f (a continuous function
    is its own approximate limit, 2.9.12, p. 159), hence
    G = h{y : y_(n+1) <= 0} with the shear h of SubgraphGraphMap.v
    ("observe that G = h{y : y_(n+1) <= 0}"). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric LipschitzUP MetricClosedBalls EuclideanLebesgueDimensions
  CenteredBallRelations PartialFunctionUP PartialFunctionBasic
  MeasureUP MeasureBasic MeasureSetDensity EuclideanBallVolume
  MeasureApproximateLimitUP
  MeasureApproximateOrderLimits ApproximateLimitOrderValues
  RealMetricBackground EuclideanApproximateRealOrder
  SlicePropertiesFlatSummable NormalTopSlab SubgraphCurrentHead
  SubgraphCurrentZeroDensity SubgraphGraphMap.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphLipschitzRegion.
Variable R : realType.
Variable n : nat.
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation V := (@centered_closed_ball_relation R [the metricType R of Z]).
Local Notation p := (@normal_top_projection R n).
Local Notation Y := (@normal_top_height R n).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Variable f : R_n R n -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R (real_norm_metric_space hNZ)
  (real_norm_metric_space hNA) setT f.

(** Source for [subgraph_lipschitz_approximate_limit]: a locally
    Lipschitzian, hence continuous, f has the approximate limit f(x) at
    every x (Federer 2.9.12, p. 159: the complement of f^(-1) W misses a
    ball about x), as used for mu = f in 4.5.9, proof of (1), p. 486.
    Supplied proof detail. *)
Lemma subgraph_lipschitz_approximate_limit (x : Z) :
  @is_measure_approximate_limit R _ (real_line_metric R) Leb V
    (partial_function_total (f : Z -> real_line_metric R)) x (f x).
Proof.
move=> W /nbhs_ballP [e he heW].
have [V0 [hV0 [M [hM hBound]]]] := @hLip x Logic.I.
have [r hr hBallV] := (metricType_numDomainType.nbhs_mdistP x V0).1 hV0.
have hVx : V0 x := nbhs_singleton hV0.
set d := Num.min r (e / M).
have hd : 0 < d by rewrite lt_min hr divr_gt0.
have hmiss z : mdist x z <= d / 2 ->
    partial_function_preimage
      (partial_function_total (f : Z -> real_line_metric R)) W z.
  rewrite inner_metric_distanceE => hz.
  have hzd : NZ (x - z) < d.
    by apply: le_lt_trans hz _; rewrite ltr_pdivrMr // ltr_pMr // ltr1n.
  move: hzd; rewrite lt_min => /andP [hzr hze].
  have hVz : V0 z.
    apply: hBallV; exact: hzr.
  have := hBound.2 x z (conj Logic.I hVx) (conj Logic.I hVz).
  rewrite !real_norm_metric_distanceE => hfz.
  exists (f z); split => //; apply: heW; rewrite real_line_ball_distance /=.
  apply: le_lt_trans hfz _; by rewrite mulrC -ltr_pdivlMr.
apply/subgraph_current_zero_density_bounds => i.
have hb : 0 <= (d / 2)^-1 by rewrite invr_ge0 divr_ge0 // ltW.
exists (Num.bound (d / 2)^-1) => r1 s hr1 hr1s hs.
have hs2 : s < d / 2.
  apply: lt_trans hs _; rewrite -[X in _ < X]invrK ltf_pV2 ?posrE //.
  - apply: lt_le_trans (archi_boundP hb) _; by rewrite ler_nat.
  - by rewrite invr_gt0 divr_gt0.
have -> : ~` partial_function_preimage
    (partial_function_total (f : Z -> real_line_metric R)) W `&`
    metric_closed_ball x r1 = set0.
  apply/seteqP; split => z // [hz hzr]; apply: hz; apply: hmiss.
  apply: le_trans hzr _; by apply: ltW; apply: lt_trans hr1s hs2.
rewrite (measure_empty (euclidean_lebesgue_is_measure R n)) lee_fin.
apply: mulr_ge0; last by apply: exprn_ge0; apply: ltW; apply: lt_trans hr1s.
apply: mulr_ge0; first by rewrite invr_ge0.
exact: ltW (euclidean_unit_ball_volumeE R n).2.
Qed.

(** Source for [subgraph_lipschitz_upper]: mu = f for locally
    Lipschitzian f, Federer 4.5.9, proof of (1), p. 486 (implicit in
    "observe that G = h{y : y_(n+1) <= 0}").  Supplied proof detail. *)
Lemma subgraph_lipschitz_upper (x : Z) :
  subgraph_current_upper f x = (f x)%:E.
Proof.
have := (euclidean_approximate_real_order_iff _ _ _).1
  (@subgraph_lipschitz_approximate_limit x).
by rewrite slice_total_postcompose => -[].
Qed.

(** Source for [subgraph_lipschitz_lower]: lambda = f for locally
    Lipschitzian f, Federer 4.5.9, (1), pp. 482 and 486.  Supplied proof
    detail. *)
Lemma subgraph_lipschitz_lower (x : Z) :
  subgraph_current_lower f x = (f x)%:E.
Proof.
have := (euclidean_approximate_real_order_iff _ _ _).1
  (@subgraph_lipschitz_approximate_limit x).
by rewrite slice_total_postcompose => -[].
Qed.

(** Source for [subgraph_lipschitz_region]: "observe that G = h{y :
    y_(n+1) <= 0}", Federer 4.5.9, proof of (1), p. 486.  Direct
    formalisation. *)
Lemma subgraph_lipschitz_region :
  subgraph_current_region f = subgraph_shear f @` [set y | Y y <= 0].
Proof.
rewrite subgraph_shear_halfspace /subgraph_current_region.
apply/seteqP; split => y; rewrite /= subgraph_lipschitz_upper lee_fin //.
Qed.

End SubgraphLipschitzRegion.
