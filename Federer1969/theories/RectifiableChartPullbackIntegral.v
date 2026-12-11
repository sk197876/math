(** This real-coefficient analytic prerequisite is used for
    Federer 4.1.28(4) to (3), pp. 385–386,
    and again for the injective-chart reduction in
    4.1.30, p. 388. It uses no equivalence
    from 4.1.28, no integer multiplicity and no
    normality hypothesis. *)
(** Federer (1969), 4.1.30, p. 388:
    the real chart density is summable after
    pulling back a summable Hausdorff field. Use
    the inverse Lipschitz Hausdorff bound of 2.10.11,
    the measure comparison integral of 2.4.4,
    and the image integral law of 2.4.18.
    No integer multiplicity or ambient Radon premise occurs. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  LipschitzUP LipschitzBasic NormMetricScaleContinuity RectifiableCompactChartsUP
  RectifiableCompactChartLaws MetricBiLipschitzHausdorff CompactLipschitzImageMass
  MeasureUP MeasureBasic MeasureSplit MeasureRestriction MeasurePushforward
  MeasureAlmostUP MeasureAlmostBasic BorelRegularMeasureUP TopologicalBorel
  ContinuousBorelPreimages ExtendedRealOrderTopology PartialFunctionUP
  PartialFunctionBasic PartialFunctionPrecomposition PartialZeroExtension
  MeasurableFunctionUP MeasurableZeroExtension RestrictedMeasurabilityConverse
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence MeasureSubsetIntegral
  RestrictedIntegralIdentity PushforwardIntegral FiniteDominatedNonnegativeIntegral
  EuclideanLebesgueDimensions EuclideanHausdorffLebesgue HausdorffMeasure
  HausdorffClosedCoverAgreement SummableRealFunctionUP RectifiableChartMeasurablePullback.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [uniform_compact_chart_pullback_measure_bound]: the
    inverse measure estimate of 2.10.11, p. 176,
    for the original chart in 4.1.30,
    p. 388. It holds on every target
    set, without a measurability assumption on that set. *)
Theorem uniform_compact_chart_pullback_measure_bound (R:realType) m n
    (lambda:R) (C:set (R_n R m)) (f:R_n R m->R_n R n):
  is_uniform_compact_rectifiable_chart lambda C f->
  forall A,
    (measure_pushforward f (measure_restrict (@euclidean_lebesgue_measure R m) C) A<=
      (lambda^+m)%:E * @hausdorff_measure R
        (inner_metric_space (@euclidean_inner_productP R n)) m A)%E.
Proof.
move=>hChart A.
pose X:=inner_metric_space (@euclidean_inner_productP R m).
pose Y:=inner_metric_space (@euclidean_inner_productP R n).
pose D:=C `&` (f @^-1` A).
have hD:D `<=` C by move=>x hx;exact:hx.1.
have hBound:=(@metric_bilipschitz_hausdorff_bounds R X Y C f lambda
  (0:R_n R m) m D (uniform_compact_chart_bilipschitz hChart) hD).2.
rewrite (euclidean_hausdorff_spherical_lebesgue D).1 in hBound.
have hImage:f @` D `<=` A.
  move=>y [x [hC hA] hXY];by rewrite -hXY.
apply:(le_trans hBound).
apply:lee_wpmul2l.
- rewrite lee_fin;exact:exprn_ge0 (rectifiable_chart_global_bound hChart).1.
- exact: (@measure_mono R Y (@hausdorff_measure R Y m)
    (@hausdorff_measure_is_measure R Y m) (f @` D) A hImage).
Qed.

(** Source for [uniform_compact_chart_nonnegative_pullback_integral]: the
    finite L1 pullback required in the one-chart
    proof of 4.1.30, p. 388. The
    bound is lambda^m times the original actual
    Hausdorff integral; the compact source and its
    zero extension, including empty charts, are retained. *)
Theorem uniform_compact_chart_nonnegative_pullback_integral (R:realType) m n
    (lambda:R) (C:set (R_n R m)) (f:R_n R m->R_n R n)
    (F:R_n R n->R) (b:R):
  0<lambda->is_uniform_compact_rectifiable_chart lambda C f->
  (forall y,0<=F y)->
  is_measure_integral (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m)
    (real_total_integrand F) b%:E->
  exists a:R,
    is_measure_subset_integral (@euclidean_lebesgue_measure R m) C
      (partial_function_precompose f (real_total_integrand F)) a%:E /\
    0<=a /\ a<=lambda^+m*b.
Proof.
move=>hLambda hChart hF hIntegral.
pose X:=inner_metric_space (@euclidean_inner_productP R m).
pose Y:=inner_metric_space (@euclidean_inner_productP R n).
pose L:=@euclidean_lebesgue_measure R m.
pose H:=@hausdorff_measure R Y m.
pose hL:=euclidean_lebesgue_is_measure R m.
pose hH:=@hausdorff_measure_is_measure R Y m.
pose mu:=measure_restrict L C.
pose hMu:=measure_restrict_is_measure hL C.
pose gamma:=measure_pushforward f mu.
pose hGamma:=measure_pushforward_is_measure f hMu.
have hC:measure_measurable L C.
  apply:(borel_regular_borel_measurable hL (euclidean_lebesgue_borel_regular R m)).
  exact:closed_borel_set (compact_closed (@metric_hausdorff R X)
    (rectifiable_chart_compact hChart)).
have hContinuous:continuous (f:X->Y).
  have hBound:=rectifiable_chart_global_bound hChart.
  apply:(@metric_fixed_lipschitz_continuous R X Y f lambda hBound.1)=>x y.
  exact:hBound.2 x y Logic.I Logic.I.
have hGammaB A (hA:@borel_set Y A):measure_measurable gamma A.
  have hPre:measure_measurable L (f @^-1` A).
    exact (@borel_regular_borel_measurable R X L hL
      (@euclidean_lebesgue_borel_regular R m) (f @^-1` A)
      (@continuous_borel_preimage X Y f hContinuous A hA)).
  exact:(measure_pushforward_restrictions_iff f L A).1 hPre C.
have hPower:0<lambda^+m:=exprn_gt0 m hLambda.
have hPositive y:(0<=(F y)%:E)%E by rewrite lee_fin;exact:hF.
pose EF := partial_function_total (fun y : Y => ((F y)%:E : extended_real_line R)).
have hGraph y z : partial_function_graph (real_total_integrand F) y z <->
    partial_function_graph EF y z.
  exact (@real_total_integrand_graph R Y F y z).
have hTarget : is_measure_integral H EF b%:E :=
  @measure_integral_graph_equivalent R Y H (real_total_integrand F) EF b%:E hGraph hIntegral.
have[d [hD [hDNonnegative hDUpper]]]:=@finite_dominated_nonnegative_integral
  R Y H gamma hH hGamma (@hausdorff_measure_borel_regular R Y m)
  (fun y=>(F y)%:E:extended_real_line R) b (lambda^+m)
  hPower hGammaB (uniform_compact_chart_pullback_measure_bound hChart)
  hPositive hTarget.
have hFinite:d \is a fin_num.
  rewrite ge0_fin_numE //.
  apply:(le_lt_trans hDUpper);rewrite -EFinM;exact:ltry.
have hCut:=@uniform_compact_chart_measurable_zero_pullback R m n lambda C f
  (extended_real_line R) 0%E (fun y=>(F y)%:E) hChart hTarget.1.
have hPre:=@zero_extension_measurable_for_restriction R X (extended_real_line R)
  L hL 0%E C (partial_function_precompose f EF) hCut.
have hSourceTotal := (@measure_pushforward_integral_iff R X Y mu hMu f EF hPre d).2 hD.
have hSource : is_measure_integral mu (partial_function_precompose f (real_total_integrand F)) d.
  apply: (@measure_integral_graph_equivalent R X mu (partial_function_precompose f EF)
    (partial_function_precompose f (real_total_integrand F)) d _ hSourceTotal).
  move=> x z; exact (iff_sym (hGraph (f x) z)).
have hSubset:=(@restricted_integral_zero_extension_iff R X L hL C
  (partial_function_precompose f (real_total_integrand F)) d hC).1 hSource.
exists (fine d);split;first by rewrite fineK //.
split.
- by move:hDNonnegative;rewrite -(fineK hFinite) lee_fin.
- by move:hDUpper;rewrite -(fineK hFinite) -EFinM lee_fin.
Qed.
