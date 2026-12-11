(** Federer (1969), 4.2.2, p. 398, supporting the assertion "If T is
    rectifiable, so are f_{#u}T and H_u(f,g)T": the m dimensional
    metric densities of 2.10.19, p. 181, and the approximate tangent
    cones of 3.2.16, p. 252, of a measure restricted to an open set O
    agree at every point of O with those of the measure itself.  These
    local facts are used to verify condition 4.1.28(5), p. 385, for the
    restriction of a rectifiable current to an open set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric PartialFunctionUP
  PositiveRadiusLimits PositiveRadiusEventualCongruence MetricClosedBalls
  MetricDensities MeasureRestriction MeasureApproximateTangentUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [positive_radius_limits_local_congr]: the upper and lower
    limits as r -> 0+ of 2.10.19, p. 181, depend only on the values for
    small r; supporting Federer 4.2.2, p. 398. *)
Lemma positive_radius_limits_local_congr (R : realType) (f g : R -> \bar R)
    (d : R) :
  0 < d -> (forall r : R, 0 < r < d -> f r = g r) ->
  positive_radius_upper_limit f = positive_radius_upper_limit g /\
  positive_radius_lower_limit f = positive_radius_lower_limit g.
Proof.
move=> hd hfg.
have h1 r : 0 < r < d -> (f r <= g r)%E by move=> hr; rewrite hfg.
have h2 r : 0 < r < d -> (g r <= f r)%E by move=> hr; rewrite hfg.
have [hl1 hu1] := positive_radius_limits_eventual_comparison hd h1.
have [hl2 hu2] := positive_radius_limits_eventual_comparison hd h2.
by split; apply/eqP; rewrite eq_le ?hu1 ?hu2 ?hl1 ?hl2.
Qed.

(** Source for [open_set_small_closed_balls]: an open set contains the
    closed balls of small radius about each of its points; supporting
    Federer 4.2.2, p. 398, through 2.10.19, p. 181. *)
Lemma open_set_small_closed_balls (R : realType) (T : metricType R)
    (O : set T) (a : T) :
  open O -> O a ->
  exists d : R, 0 < d /\ forall r, r < d -> metric_closed_ball a r `<=` O.
Proof.
rewrite openE=> hO ha.
have [e he hBall] := proj1 (metricType_numDomainType.nbhs_mdistP a O) (hO a ha).
exists e; split=> // r hr y hy; apply: hBall.
exact: le_lt_trans hy hr.
Qed.

(** Source for [metric_density_open_restrict]: for an open set O and a
    point a of O, the upper and lower m dimensional densities of
    2.10.19, p. 181, of mu restricted to O at a equal those of mu;
    supporting Federer 4.2.2, p. 398. *)
Lemma metric_density_open_restrict (R : realType) (T : metricType R) m
    (mu : set T -> \bar R) (O : set T) (a : T) :
  open O -> O a ->
  upper_metric_density m (measure_restrict mu O) a =
    upper_metric_density m mu a /\
  lower_metric_density m (measure_restrict mu O) a =
    lower_metric_density m mu a.
Proof.
move=> hO ha.
have [d [hd hBall]] := open_set_small_closed_balls hO ha.
apply: (positive_radius_limits_local_congr hd)=> r /andP [_ hr].
rewrite /metric_ball_density /measure_restrict.
by rewrite (setIidr (hBall r hr)).
Qed.

(** Source for [metric_density_open_restrict_graph]: the same assertion
    for the common density of 2.10.19, p. 181, as a partial function;
    supporting Federer 4.2.2, p. 398. *)
Lemma metric_density_open_restrict_graph (R : realType) (T : metricType R) m
    (mu : set T -> \bar R) (O : set T) (a : T) (y : \bar R) :
  open O -> O a ->
  partial_function_graph (metric_density m (measure_restrict mu O)) a y <->
  partial_function_graph (metric_density m mu) a y.
Proof.
move=> hO ha; have [hu hl] := metric_density_open_restrict m mu hO ha.
by rewrite /= hu hl.
Qed.

(** Source for [approximate_tangent_cone_open_restrict]: the approximate
    tangent cone of 3.2.16, p. 252, of phi restricted to an open set O
    at a point of O equals that of phi; supporting Federer 4.2.2,
    p. 398. *)
Lemma approximate_tangent_cone_open_restrict (R : realType) (X : lmodType R)
    (NX : X -> R) (hNX : is_real_norm NX) (phi : set X -> \bar R) m
    (O : set X) (a : X) :
  @open (real_norm_metric_space hNX) O -> O a ->
  measure_approximate_tangent_cone hNX (measure_restrict phi O) m a =
    measure_approximate_tangent_cone hNX phi m a.
Proof.
move=> hO ha.
have hEq S : measure_restrict (measure_restrict phi O) (~` S) =
    measure_restrict (measure_restrict phi (~` S)) O.
  apply: funext=> B; rewrite /measure_restrict; congr phi.
  by rewrite setIA (setIC O) -setIA.
rewrite /measure_approximate_tangent_cone; apply/seteqP; split=> v hv S hS.
- apply: hv; rewrite hEq.
  exact: (metric_density_open_restrict_graph m _ _ hO ha).2 hS.
- apply: hv; rewrite hEq in hS.
  exact: (metric_density_open_restrict_graph m _ _ hO ha).1 hS.
Qed.
