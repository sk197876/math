(** Federer (1969), 4.2.15, p. 412, lines 25–26: "Since
    ||T|| C = 0 we infer from 3.3.15 and 4.2.14 that R^n is ||T||
    rectifiable."  The positive upper density of
    BoundaryRectifiabilityDensityNull is the hypothesis of 3.3.15,
    p. 251, with W = R^n; it gives a set Q, countably
    (||T||, m) rectifiable, whose complement has Lebesgue null
    projections for almost all orthogonal projections.  Every compact
    subset of the complement is then integral-geometric null
    (2.10.5 and the null-set criterion of 2.10.6) and ||T|| null by
    4.2.14, p. 410, in the form of 4.1.21, p. 378.  The compact inner
    approximation of 2.2.3, p. 61, gives ||T||(R^n ~ Q) = 0. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP RealMetricBackground NormMetric
  NormDifferentialUP InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  CurrentDomain CurrentSpaces CurrentBoundary CurrentMassSealed
  CurrentIntegrationCriterion NormalisedCurrentSealed NormalCurrentsUP
  IntegralCurrentInclusions CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws MeasurePushforward MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  BorelRegularMeasureUP TopologicalBorel MetricDensities MeasureRestriction
  LipschitzFunctionCompact EuclideanClosedBallCompact
  ProperMetricCompactApproximation StructureConeUP
  StructurePositiveDensityDecomposition RectifiableSetUP
  OrthogonalProjectionProbability EuclideanProjectionSpace
  EuclideanLebesgueDimensions ProjectedVolumeMeasurability
  IntegralGeometricMeasure IntegralGeometricNullSets CurrentFlatNullVariation
  BoundaryRectifiabilityIsoperimetric BoundaryRectifiabilityBallSlice
  BoundaryRectifiabilityDensityNull.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Carrier.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation C k := (@current_space R h2 n Full hFull k).
Local Notation bd k := (@current_boundary R h2 n k Full hFull).
Local Notation UT := (current_domain R n Full).
Variable k : nat.
Hypothesis hkn : (k.+1 <= n)%N.
Variable T : C k.+1.
Hypothesis hNormal : @is_normal_current R h2 n Full hFull k.+1 T.
Hypothesis hCycle : bd k T = 0.
Local Notation hT := hNormal.1.1.
Local Notation mu := (@NormalisedCurrent.measure R h2 n k.+1 Full hFull T hT).
Local Notation iv := (inner_variation hNormal).
Variable gamma : R.
Hypothesis hgamma : 0 <= gamma.
Hypothesis hIso : forall j, k = j.+1 ->
  @isoperimetric_inequality_with_constant R h2 n gamma j.
Hypothesis hRect : has_rectifiable_ball_boundaries hT.

(** Source for [inner_variation_structure]: ||T|| satisfies the
    measure hypothesis of 3.3.15, p. 251, since closed sets are
    ||T|| measurable by 2.2.3, p. 61. *)
Lemma inner_variation_structure : is_structure_measure iv.
Proof.
have hm := inner_variation_measure hNormal.
have hBR := inner_variation_borel_regular hNormal.
split=> // S hS.
rewrite -[S]setCK; apply: measure_measurable_complement.
exact: (borel_regular_open_measurable hBR (closed_openC hS)).
Qed.

(** Source for [inner_variation_trace]: ||T|| A is the measure of
    the trace of A on the current domain, 4.1.7, p. 358. *)
Lemma inner_variation_trace (A : set IT) :
  iv A = mu [set x : UT | A (set_val x)].
Proof.
by rewrite /inner_variation (current_open_ambient_variation_actual hT).
Qed.

(** Source for [projection_null_compact_null]: a compact set whose
    images under almost all orthogonal projections onto R^m are
    Lebesgue null has ||T|| measure zero, by 2.10.6 and 4.2.14,
    p. 410 (proved as the corollary of 4.1.21, p. 378). *)
Lemma projection_null_compact_null (K : set IT) :
  compact K ->
  measure_almost_everywhere (@orthogonal_projection_probability R n k.+1 hkn)
    [set p | euclidean_lebesgue_measure k.+1
      (euclidean_projection_linear p @` K) = 0] ->
  iv K = 0.
Proof.
move=> hK hProj.
have hIG : @integral_geometric_measure R n k.+1 hkn 1%E K = 0.
  apply/(integral_geometric_projection_null_iff hkn K (lexx _)).
  exists K; split=> //; split.
    exact: closed_borel_set (compact_closed (@metric_hausdorff R IT) hK).
  by [].
have hFlat := (normal_current_flat_finite_mass hNormal).
rewrite inner_variation_trace.
exact: (@current_flat_integral_geometric_null_variation_for_representation
  R h2 n k.+1 hkn Full hFull T hT K (ltn0Sn k) hFlat.1 hFlat.2
  (fun _ _ => Logic.I) hIG).
Qed.

(** Source for [rectifiable_carrier]: R^n is ||T|| rectifiable,
    Federer 4.2.15, p. 412, lines 25–26, from 3.3.15, p. 251, and
    4.2.14, p. 410: ||T|| is carried by a countably m rectifiable
    set. *)
Theorem rectifiable_carrier :
  exists S : set IT, is_countably_m_rectifiable k.+1 S /\ iv (~` S) = 0.
Proof.
have hm := inner_variation_measure hNormal.
have hBR := inner_variation_borel_regular hNormal.
have hDens := positive_upper_density_ae hCycle hgamma hIso hRect.
have [Q [[_ [S [hS hQS]]] [hQ [_ hProj]]]] :=
  @federer_3_3_15 R n k.+1 hkn iv setT inner_variation_structure
    (inner_variation_finite hNormal) hDens.
exists S; split=> //.
have hCQ : iv (~` Q) = 0.
  have hCm : measure_measurable iv (~` Q) := measure_measurable_complement hQ.
  have hCfin : (iv (~` Q) < +oo)%E.
    exact: le_lt_trans (measure_mono hm (subsetT _))
      (inner_variation_finite hNormal).
  have hProper : metric_boundedly_compact IT.
    by move=> b r _; exact: euclidean_closed_metric_ball_compact.
  have [K [hK [hKQ [_ hRest]]]] := @proper_metric_finite_compact_approximation
    R IT iv hm hBR (~` Q) 0 hProper hCm hCfin.
  have hKnull j : iv (K j) = 0.
    apply: projection_null_compact_null; first exact: hK.
    apply: (measure_almost_everywhere_mono _ _ hProj).
      exact: theta_star_is_measure.
    move=> p /= hp; apply/eqP; rewrite eq_le.
    rewrite (measure_nonnegative (euclidean_lebesgue_is_measure R k.+1)).
    rewrite andbT -hp; apply: measure_mono.
      exact: euclidean_lebesgue_is_measure.
    by move=> y [x hx <-]; exists x => //; split=> //; exact: hKQ hx.
  have hU : iv (\bigcup_j K j) = 0.
    exact: (@measure_null_countable_union R IT nat iv hm setT K
      (countableP _) (fun j _ => hKnull j)).
  apply: (measure_null_subset hm _ (measure_null_union hm hRest hU)).
  move=> x hx; case: (pselect ((\bigcup_j K j) x)) => [h|h].
    by right.
  by left.
apply: (measure_null_subset hm _ (measure_null_union hm hCQ hQS)).
move=> x hx; case: (pselect (Q x)) => [h|h].
  by right.
by left.
Qed.
End Carrier.
