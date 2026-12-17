(** Federer (1969), 4.3.5, p. 442: the scalar ball averages of each
    test evaluation differentiate the original summable representative. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions EuclideanBallVolume BorelRegularMeasureUP
  TopologicalBorel MetricClosedBalls CenteredBallRelations
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralUniqueness MeasureSubsetIntegral PartialFunctionUP
  PartialZeroExtension SummableRealFunctionUP SummableSubsetRestriction
  LocalAbsoluteIntegrability SummablePrimitiveDifferentiation MeasureDifferentiation
  CoveringBallIntegralQuotientLimit CurrentLipschitzLebesgueActionLebesguePoints
  MapSliceBallForm MapSliceLimitExtension.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_iterated_subset_scalar_integral]: the real
    value of a summable subset integral in the averages of Federer
    4.3.5, p. 442. The value is selected from the original graph of
    2.4.10, p. 85. *)
Definition slice_iterated_subset_scalar_integral (R : realType)
    (X : choiceType) (mu : set X -> \bar R) (A : set X) (u : X -> R) : R :=
  xget 0 [set b : R | is_measure_subset_integral mu A
    (real_total_integrand u) b%:E].

(** Source for [slice_iterated_subset_scalar_integral_spec]: the
    actual subset integral of a summable real coefficient in Federer
    4.3.5, p. 442, exists on every measurable set, by 2.4.10, p. 85. *)
Lemma slice_iterated_subset_scalar_integral_spec (R : realType)
    (X : choiceType) (mu : set X -> \bar R) (hm : is_measure mu)
    (A : set X) (u : X -> R) :
  measure_measurable mu A -> is_measure_summable mu (real_total_integrand u) ->
  is_measure_subset_integral mu A (real_total_integrand u)
    (slice_iterated_subset_scalar_integral mu A u)%:E.
Proof.
move=> hA hu.
have h := @summable_measurable_zero_extension R X mu hm A _ hA hu.
apply: xgetPex h.
Qed.

Section SliceIteratedScalarAverages.
Variable R : realType.
Variable d : nat.
Local Notation X := (R_n R d).
Local Notation N := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation M := (real_norm_metric_space hN).
Local Notation Leb := (@euclidean_lebesgue_measure R d).
Local Notation hLeb := (euclidean_lebesgue_is_measure R d).
Local Notation vol r := (euclidean_unit_ball_volume R d * r ^+ d).
Local Notation B y r := (@metric_closed_ball R [the metricType R of M] y r).

(** Source for [slice_iterated_scalar_ball_mean]: a test evaluation
    of the averages in Federer 4.3.5, p. 442, with the printed
    alpha(d) r^d normalization. *)
Definition slice_iterated_scalar_ball_mean (u : X -> R) (y : X) (r : R) : R :=
  slice_iterated_subset_scalar_integral Leb (B y r) u / vol r.

(** Source for [slice_iterated_ball_measurable]: the original closed
    Euclidean balls of Federer 4.3.5, p. 442, are measurable.
    Supporting lemma. *)
Lemma slice_iterated_ball_measurable (y : X) (r : R) :
  measure_measurable Leb (B y r).
Proof.
apply: (borel_regular_borel_measurable hLeb
  (euclidean_lebesgue_borel_regular R d)).
exact: closed_borel_set
  (@metric_closed_ball_closed R [the metricType R of
    inner_metric_space (@euclidean_inner_productP R d)] y r).
Qed.

(** Source for [slice_iterated_scalar_ball_mean_limit]: the scalar
    application of 2.9.8–2.9.9 on p. 442 of Federer 4.3.5, for
    each of the successive averages on a Euclidean block. *)
Lemma slice_iterated_scalar_ball_mean_limit (u : X -> R) :
  is_measure_summable Leb (real_total_integrand u) ->
  measure_almost_everywhere Leb [set y |
    map_slice_radial_limit (slice_iterated_scalar_ball_mean u y) (u y)].
Proof.
move=> hu.
have [a ha] := hu.
pose I := real_total_integrand u.
pose V := @centered_closed_ball_relation R [the metricType R of M].
have hLoc := @summable_locally_absolutely_integrable R
  [the metricType R of M] Leb hLeb I hu.
have hDiff := @federer_2_9_8 R [the metricType R of M] Leb V I
  (@current_lipschitz_lebesgue_action_derivation_context R d) ha.1 hLoc.
apply: (measure_almost_everywhere_mono hLeb _ hDiff)=> y [c [hc hGraph]].
have hEq : (u y)%:E = c := (real_total_integrand_graph u y c).1 hGraph.
rewrite -hEq in hc.
have hVolume r : 0 < r -> exists m : R, Leb (B y r) = m%:E /\ 0 < m.
  move=> hr; exists (vol r); split.
    exact: (@map_slice_ball_volume R d y r (ltW hr)).
  by rewrite mulr_gt0 ?exprn_gt0 //; exact: (euclidean_unit_ball_volumeE R d).2.
have hInt r : 0 < r ->
    exists J : R, is_measure_subset_integral Leb (B y r) I J%:E.
  move=> _; exists (slice_iterated_subset_scalar_integral Leb (B y r) u).
  exact (@slice_iterated_subset_scalar_integral_spec R
    [the choiceType of inner_metric_space (@euclidean_inner_productP R d)]
    Leb hLeb (B y r) u (slice_iterated_ball_measurable y r) hu).
have hLim := @covering_ball_integral_quotient_limit R [the metricType R of M]
  Leb I y _ hVolume hInt hc.
move=> e he; have [delta [hDelta hSmall]] := hLim e he.
exists delta; split=> // r hr hrd.
have [J [m [hM [_ [hJ hQ]]]]] := hSmall r hr hrd.
have hKnown := @slice_iterated_subset_scalar_integral_spec R
  [the choiceType of inner_metric_space (@euclidean_inner_productP R d)]
  Leb hLeb (B y r) u (slice_iterated_ball_measurable y r) hu.
have hJ' := EFin_inj (measure_integral_unique hKnown hJ).
have hM' := EFin_inj
  (etrans (esym (@map_slice_ball_volume R d y r (ltW hr))) hM).
by rewrite /slice_iterated_scalar_ball_mean hJ' hM'.
Qed.

End SliceIteratedScalarAverages.
