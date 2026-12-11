(** This real-coefficient analytic prerequisite is used for
    Federer 4.1.28(4) to (3), pp. 385–386,
    and again for the injective-chart reduction in
    4.1.30, p. 388. It uses no equivalence
    from 4.1.28, no integer multiplicity and no
    normality hypothesis. *)
(** Federer (1969), 4.1.30, p. 388:
    the signed real chart coefficient is L1.
    The inverse Lipschitz integral bound supplies a
    finite majorant before any current is constructed. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  RectifiableCompactChartsUP PartialFunctionUP PartialFunctionBasic
  PartialFunctionPrecomposition PartialZeroExtension TotalScalarCutoff
  RealSubsetIntegralGraph MeasureUP MeasureAlmostUP MeasurableFunctionUP
  MeasurableGraphEquivalence MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableTotalBasic SummableRealFunctionUP SummableRealNormed
  TotalScalarMeasurability TotalVectorNormIntegrability RealMetricBackground
  RealNormUP NormMetric MeasureSubsetIntegral HausdorffMeasure
  EuclideanLebesgueDimensions VectorDaniellPairingMeasurability
  RectifiableChartMeasurablePullback RectifiableChartPullbackIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [uniform_compact_chart_scalar_cutoff_measurable]: the
    original zero-off-chart coefficient in the one-chart
    argument of 4.1.30, p. 388, is
    measurable by the already proved completed preimage
    law. The original opaque characteristic cutoff is reused. *)
Lemma uniform_compact_chart_scalar_cutoff_measurable (R:realType) m n
    (lambda:R) (C:set (R_n R m)) (f:R_n R m->R_n R n)
    (q:R_n R n->R):
  is_uniform_compact_rectifiable_chart lambda C f->
  is_measure_measurable_function (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m)
    (partial_function_total (fun y=>(q y:real_line_metric R)))->
  is_measure_measurable_function (@euclidean_lebesgue_measure R m)
    (partial_function_total (fun a=>(total_scalar_cutoff C (fun a=>q (f a)) a:
      real_line_metric R))).
Proof.
move=>hChart hQ.
have hCut:=@uniform_compact_chart_measurable_zero_pullback R m n lambda C f
  (real_line_metric R) 0%R q hChart hQ.
apply:(measurable_function_graph_equivalent _ hCut)=>a v.
case:(pselect (C a))=>hA.
- rewrite (partial_function_zero_extension_on _ _ _ hA).
  change (q (f a) = v <-> total_scalar_cutoff C (fun x => q (f x)) a = v).
  by rewrite (total_scalar_cutoff_on _ hA).
- rewrite (partial_function_zero_extension_off _ _ _ hA).
  change (v = 0 <-> total_scalar_cutoff C (fun x => q (f x)) a = v).
  rewrite (total_scalar_cutoff_off _ hA); split=> h; exact (esym h).
Qed.

(** Source for [uniform_compact_chart_scalar_lone]: the scalar
    field giving the source density in 4.1.30,
    p. 388, is summable with a finite
    lambda^m bound. Only the compact chart is
    used; q need not be summable outside its image. *)
Theorem uniform_compact_chart_scalar_lone (R:realType) m n
    (lambda:R) (C:set (R_n R m)) (f:R_n R m->R_n R n)
    (q F:R_n R n->R) (b:R):
  0<lambda->is_uniform_compact_rectifiable_chart lambda C f->
  is_measure_measurable_function (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m)
    (partial_function_total (fun y=>(q y:real_line_metric R)))->
  (forall y,0<=F y)->
  is_measure_integral (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m)
    (real_total_integrand F) b%:E->
  (forall a,C a->`|q (f a)|<=F (f a))->
  let q0:=total_scalar_cutoff C (fun a=>q (f a)) in
  is_measure_measurable_function (@euclidean_lebesgue_measure R m)
    (partial_function_total (fun a=>(q0 a:real_line_metric R))) /\
  exists c:R,is_measure_integral (@euclidean_lebesgue_measure R m)
    (real_total_integrand (fun a=>`|q0 a|)) c%:E /\ c<=lambda^+m*b.
Proof.
move=>hLambda hChart hQ hPositive hIntegral hBound q0.
pose X:=R_n R m.
pose L:=@euclidean_lebesgue_measure R m.
pose hL:=euclidean_lebesgue_is_measure R m.
pose H:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose hH:=@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
have hQ0:=uniform_compact_chart_scalar_cutoff_measurable hChart hQ.
split;first exact:hQ0.
have[a [hPullback [_ hAUpper]]]:=uniform_compact_chart_nonnegative_pullback_integral
  hLambda hChart hPositive hIntegral.
pose F0:=total_scalar_cutoff C (fun x=>F (f x)).
have hMajorantIntegral:is_measure_integral L (real_total_integrand F0) a%:E.
  apply:(measure_integral_graph_equivalent _ hPullback)=>x y.
  case:(pselect (C x))=>hX.
  - rewrite (partial_function_zero_extension_on _ _ _ hX)
      (@real_total_integrand_graph R X F0 x y) /F0 (total_scalar_cutoff_on _ hX).
    exact (@real_total_integrand_graph R (R_n R n) F (f x) y).
  - rewrite (partial_function_zero_extension_off _ _ _ hX)
      (@real_total_integrand_graph R X F0 x y) /F0 (total_scalar_cutoff_off _ hX).
    split=> h; exact (esym h).
have hAbsMeas:=@total_vector_norm_integrand_measurable R X R^o
  (fun c:R=>`|c|) (scalar_absolute_value_norm R) L hL q0
  (real_total_scalar_measurable hL hQ0).
have hDominates x : `| `|q0 x| | <= F0 x.
  rewrite normr_id.
  case:(pselect (C x))=>hX.
  - rewrite /q0 /F0 !total_scalar_cutoff_on //;exact:hBound x hX.
  - by rewrite /q0 /F0 !total_scalar_cutoff_off // normr0.
have[c [hC hCUpper]]:=real_total_dominated_integral hL hAbsMeas
  hMajorantIntegral hDominates.
exists c;split;first exact:hC.
exact:le_trans (le_trans (ler_norm c) hCUpper) hAUpper.
Qed.
