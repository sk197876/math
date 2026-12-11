(** This real-coefficient analytic prerequisite is used for
    Federer 4.1.28(4) to (3), pp. 385–386,
    and again for the injective-chart reduction in
    4.1.30, p. 388. It uses no equivalence
    from 4.1.28, no integer multiplicity and no
    normality hypothesis. *)
(** Federer (1969), 4.1.30, p. 388:
    pull a Hausdorff-measurable density back through
    one original compact injective chart. The proof
    reuses the completed Borel preimage criterion of
    3.2.5 and the inverse Hausdorff bound of
    2.10.11; no ambient sigma-finiteness is assumed. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import PartialFunctionPreimages
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  LipschitzUP LipschitzBasic NormMetricScaleContinuity RectifiableCompactChartsUP
  RectifiableCompactChartLaws CompactLipschitzImageMass MetricBiLipschitzNullPullback
  MeasureUP MeasureBasic MeasureSplit MeasureFiniteClosure MeasureAlmostUP
  MeasureAlmostBasic BorelRegularMeasureUP TopologicalBorel BorelFunctionBasic
  CompletedBorelRelativePreimage CountablyMeasurableUP CountablyMeasurableBasic EuclideanLebesgueDimensions
  EuclideanHausdorffLebesgue HausdorffMeasure HausdorffClosedCoverAgreement
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  PartialZeroExtension PartialZeroExtensionLaws MeasurableFunctionUP
  MeasurableZeroExtension.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [uniform_compact_chart_completed_preimage]: the
    completed measurable pullback in the injective-chart
    reduction of 4.1.30, p. 388. Only
    the compact chart image must have finite
    Hausdorff measure; the ambient measure may be infinite. *)
Theorem uniform_compact_chart_completed_preimage (R:realType) m n
    (lambda:R) (C:set (R_n R m)) (f:R_n R m->R_n R n)
    (A:set (R_n R n)):
  is_uniform_compact_rectifiable_chart lambda C f->
  measure_measurable (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m) A->
  measure_measurable (@euclidean_lebesgue_measure R m) (C `&` (f @^-1` A)).
Proof.
move=>hChart hA.
pose X:=inner_metric_space (@euclidean_inner_productP R m).
pose Y:=inner_metric_space (@euclidean_inner_productP R n).
pose L:=@euclidean_lebesgue_measure R m.
pose H:=@hausdorff_measure R Y m.
pose hL:=euclidean_lebesgue_is_measure R m.
pose hH:=@hausdorff_measure_is_measure R Y m.
have hBound:=rectifiable_chart_global_bound hChart.
have hLip:=metric_lipschitz_of_bound hBound.
have hContinuous:continuous (f:X->Y).
  apply:(@metric_fixed_lipschitz_continuous R X Y f lambda hBound.1)=>x y.
  exact:hBound.2 x y Logic.I Logic.I.
have hC:@borel_set X C.
  exact:closed_borel_set (compact_closed (@metric_hausdorff R X)
    (rectifiable_chart_compact hChart)).
have hImage:measure_countably_measurable H (f @` C).
  apply:finite_measurable_set_countably_measurable.
  - apply:(borel_regular_borel_measurable hH (@hausdorff_measure_borel_regular R Y m)).
    exact:closed_borel_set (compact_closed (@metric_hausdorff R Y)
      (uniform_compact_chart_image_compact hChart)).
  - exact:compact_lipschitz_image_finite_hausdorff_mass hLip
      (rectifiable_chart_compact hChart).
have hNull N:H N=0->L (C `&` (f @^-1` N))=0.
  move=>hN.
  have hImageNull:f @` (C `&` (f @^-1` N)) `<=` N.
    move=>y [x [hx hFx] hXY];by rewrite -hXY.
  have hSource:=@metric_bilipschitz_null_pullback R X Y C
    (C `&` (f @^-1` N)) f lambda m (0:R_n R m) N
    (uniform_compact_chart_bilipschitz hChart)
    (fun x hx=>hx.1) hImageNull hN.
  by rewrite (euclidean_hausdorff_spherical_lebesgue _).1 in hSource.
have hBorel B : @borel_set [the topologicalType of X] B ->
    measure_measurable L B.
  move=> hB; exact (@borel_regular_borel_measurable R X L hL
    (euclidean_lebesgue_borel_regular R m) B hB).
exact (@completed_borel_relative_preimage R X Y L H hL hH
  (@hausdorff_measure_borel_regular R Y m) f C hBorel
  (continuous_borel_function hContinuous) hC hImage hNull A hA).
Qed.

(** Source for [uniform_compact_chart_measurable_zero_pullback]: the
    pulled-back density in the original one-chart
    proof of 4.1.30, p. 388. Its
    zero extension is measurable on the entire
    parameter space, with no assertion about values
    of the uncut pullback outside the chart. *)
Theorem uniform_compact_chart_measurable_zero_pullback (R:realType) m n
    (lambda:R) (C:set (R_n R m)) (f:R_n R m->R_n R n)
    (Z:topologicalType) (zero:Z) (g:R_n R n->Z):
  is_uniform_compact_rectifiable_chart lambda C f->
  is_measure_measurable_function (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m) (partial_function_total g)->
  is_measure_measurable_function (@euclidean_lebesgue_measure R m)
    (partial_function_zero_extension zero C
      (partial_function_precompose f (partial_function_total g))).
Proof.
move=>hChart hG.
pose L:=@euclidean_lebesgue_measure R m.
pose hL:=euclidean_lebesgue_is_measure R m.
have hC:measure_measurable L C.
  apply: (@borel_regular_borel_measurable R (inner_metric_space (@euclidean_inner_productP R m))
    L hL (@euclidean_lebesgue_borel_regular R m) C).
  exact:closed_borel_set (compact_closed
    (@metric_hausdorff R (inner_metric_space (@euclidean_inner_productP R m)))
    (rectifiable_chart_compact hChart)).
constructor.
- apply: (@zero_extension_conull_domain R _ Z L hL zero C
    (partial_function_precompose f (partial_function_total g))).
  have hDomain:partial_function_domain
      (partial_function_precompose f (partial_function_total g))=setT.
    apply/seteqP;split=>x _;first exact Logic.I.
    exists (g (f x));reflexivity.
  rewrite hDomain;exact:measure_almost_everywhere_true hL.
- move=>O hO;rewrite partial_zero_extension_preimage.
  apply:(measure_measurable_union hL).
  + have hPre:=measurable_function_open_preimage hG hO.
    rewrite partial_function_total_preimage in hPre.
    have hTrace:=uniform_compact_chart_completed_preimage hChart hPre.
    have hSame:C `&` partial_function_preimage
        (partial_function_precompose f (partial_function_total g)) O=
        C `&` (f @^-1` (g @^-1` O)).
      by rewrite partial_function_precompose_preimage partial_function_total_preimage.
    rewrite hSame;exact:hTrace.
  + case:(pselect (O zero))=>hZero.
    * have hSame:[set x|~C x /\ O zero]=~` C.
        apply/seteqP;split=>x;first by move=>[].
        by move=>hx;split.
      rewrite hSame;exact:measure_measurable_complement hC.
    * have hSame:[set x|~C x /\ O zero]=set0.
        apply/seteqP;split=>x;last by move=>[].
        by move=>[_ hx];exact:hZero hx.
      rewrite hSame;exact:measure_measurable_empty hL.
Qed.
