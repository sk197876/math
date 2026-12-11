(** Federer (1969), 4.2.15, p. 412, lines 25--30. A finite
    Radon measure with positive upper density and the null-set
    criterion of 4.2.14 is carried by compact rectifiable charts. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP RealMetricBackground NormMetric
  NormDifferentialUP InnerNorm InnerMetric GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure MeasureRestriction
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP TopologicalBorel
  MetricDensities ProperMetricCompactApproximation StructureConeUP
  LipschitzFunctionCompact
  StructurePositiveDensityDecomposition RectifiableSetUP
  EuclideanClosedBallCompact
  OrthogonalProjectionProbability EuclideanProjectionSpace
  EuclideanLebesgueDimensions ProjectedVolumeMeasurability
  HausdorffMeasure BoundaryRectifiabilityChartCover
  RectifiableCompactChartsUP RectifiableCompactCharts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryDensityChartCover.
Variable R : realType.
Variables n k : nat.
Hypothesis hkn : (k.+1 <= n)%N.
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Src := (R_n R k.+1).
Local Notation X := (R_n R n).
Local Notation H := (@hausdorff_measure R IT k.+1).
Variable mu : set IT -> \bar R.
Hypothesis hm : is_measure mu.
Hypothesis hr : is_radon_measure mu.
Hypothesis hFinite : (mu setT < +oo)%E.

(** Source for [nu_boundary_density_rectifiable_carrier]: the
    3.3.15 measure decomposition and null-set theorem in Federer
    4.2.15, p. 412, lines 25--26. *)
Lemma nu_boundary_density_rectifiable_carrier :
  measure_almost_everywhere_on mu setT [set a |
    (0 < upper_metric_density k.+1 (measure_restrict mu setT) a)%E] ->
  (forall (K : set IT), compact K ->
    measure_almost_everywhere (@orthogonal_projection_probability R n k.+1 hkn)
      [set p | euclidean_lebesgue_measure k.+1
        (euclidean_projection_linear p @` K) = 0%E] -> mu K = 0%E) ->
  exists S : set IT, is_countably_m_rectifiable k.+1 S /\ mu (~` S) = 0%E.
Proof.
move=> hDens hProjNull.
have hBR := radon_borel_regular hm hr.
have hStructure : is_structure_measure mu.
  split=> // S hS.
  rewrite -[S]setCK; apply: measure_measurable_complement.
  exact: (@borel_regular_open_measurable R IT mu hBR _ (closed_openC hS)).
have [Q [[_ [S [hS hQS]]] [hQ [_ hProj]]]] :=
  @federer_3_3_15 R n k.+1 hkn mu setT hStructure hFinite hDens.
exists S; split=> //.
have hCQ : mu (~` Q) = 0.
  have hCm : measure_measurable mu (~` Q) := measure_measurable_complement hQ.
  have hCfin : (mu (~` Q) < +oo)%E.
    exact: le_lt_trans (measure_mono hm (subsetT _))
      hFinite.
  have hProper : metric_boundedly_compact IT.
    by move=> b r _; exact: euclidean_closed_metric_ball_compact.
  have [K [hK [hKQ [_ hRest]]]] := @proper_metric_finite_compact_approximation
    R IT mu hm hBR (~` Q) 0 hProper hCm hCfin.
  have hKnull j : mu (K j) = 0.
    apply: hProjNull; first exact: hK.
    apply: (measure_almost_everywhere_mono _ _ hProj).
      exact: theta_star_is_measure.
    move=> p /= hp; apply/eqP; rewrite eq_le.
    rewrite (measure_nonnegative (euclidean_lebesgue_is_measure R k.+1)).
    rewrite andbT -hp; apply: measure_mono.
      exact: euclidean_lebesgue_is_measure.
    by move=> y [x hx <-]; exists x => //; split=> //; exact: hKQ hx.
  have hU : mu (\bigcup_j K j) = 0.
    exact: (@measure_null_countable_union R IT nat mu hm setT K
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

(** Source for [nu_boundary_density_compact_chart_cover]: apply
    3.2.18 to the rectifiable carrier in Federer 4.2.15,
    p. 412, lines 26--30. *)
Lemma nu_boundary_density_compact_chart_cover :
  (exists S : set IT, is_countably_m_rectifiable k.+1 S /\ mu (~` S) = 0%E) ->
  (forall E, H E = 0%E -> mu E = 0%E) ->
  exists (D : set (set IT * nat)) (K : set IT * nat -> set Src)
    (psi : set IT * nat -> Src -> X),
    countable D /\
    (forall p, D p -> is_uniform_compact_rectifiable_chart 2 (K p) (psi p)) /\
    mu (~` \bigcup_(p in D) (psi p @` K p)) = 0%E.
Proof.
move=> hCar hHnull.
have [S [[Cf [hCf [hCfR hSeq]]] hSnull]] := hCar.
have hTwo : 1 < 2 :> R by rewrite ltr1n.
have hData (F : set IT) : exists KP : (nat -> set Src) * (nat -> Src -> X),
    Cf F -> exists W : set IT, F `<=` W /\
      (forall i, is_uniform_compact_rectifiable_chart 2 (KP.1 i) (KP.2 i)) /\
      H (W `\` \bigcup_i (KP.2 i @` KP.1 i)) = 0%E.
  case: (pselect (Cf F)) => [hF|hF]; last first.
    by exists (fun _ => set0, fun _ _ => 0).
  have [W [hW [hFW hWR]]] := rectifiable_compact_envelope (hCfR F hF).
  have [Kc [psic [hCharts [_ hNull]]]] := @federer_3_2_18 R k.+1 n 2 W hWR
    (@compact_hausdorff_measurable R k n W hW) hTwo.
  exists (Kc, psic) => _; exists W; split=> //; split=> //.
  by move=> i; exact: (hCharts i).1.
have [KP hKP] := choice hData.
pose K (p : set IT * nat) := (KP p.1).1 p.2.
pose psi (p : set IT * nat) := (KP p.1).2 p.2.
exists (Cf `*` setT), K, psi; split.
  exact: countableX hCf (countableP _).
split.
  move=> [F i] [hF _]; have [W [_ [hCh _]]] := hKP F hF.
  exact: hCh i.
have hRem F : Cf F -> exists W, F `<=` W /\
    mu (W `\` \bigcup_i (psi (F, i) @` K (F, i))) = 0%E.
  move=> hF; have [W [hFW [_ hNull]]] := hKP F hF.
  by exists W; split=> //; exact: hHnull.
have hRem2 F : exists W, Cf F -> F `<=` W /\
    mu (W `\` \bigcup_i (psi (F, i) @` K (F, i))) = 0%E.
  case: (pselect (Cf F)) => [hF|hF]; last by exists set0.
  by have [W hW] := hRem F hF; exists W.
have [Wf hWf] := choice hRem2.
have hU : mu (\bigcup_(F in Cf) (Wf F `\` \bigcup_i (psi (F, i) @` K (F, i))))
    = 0%E.
  apply: (@measure_null_countable_union R IT _ mu hm Cf) => // F hF.
  exact: (hWf F hF).2.
apply: (measure_null_subset hm _ (measure_null_union hm hSnull hU)).
move=> x hx; case: (pselect (S x)) => [hS|hS]; last by left.
right; rewrite hSeq in hS; have [F hF hFx] := hS.
exists F => //; split; first exact: (hWf F hF).1.
move=> [i _ hi]; apply: hx; exists (F, i) => //.
Qed.
End NuBoundaryDensityChartCover.
