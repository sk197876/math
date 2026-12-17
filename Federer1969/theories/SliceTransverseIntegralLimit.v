(** Federer (1969), 4.3.11, p. 449: the pointwise fibre integral
    varies continuously at a transverse level. For the coordinate
    integrals the convergence is that of 2.4.9, p. 85. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealMetricBackground MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralUniqueness MeasureBoundedConvergence
  SummableRealFunctionUP PartialFunctionBasic PartialExtendedArithmetic PartialExtendedOrderLoci
  PartialAbsolutePartsGraph PartialDominatedConvergence RealErrorOrderLimit NaturalScaledReciprocalTail.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [slice_transverse_integral_limit]: the coordinate
    proof at the end of 4.3.11, p. 449, with Lebesgue's bounded
    convergence from 2.4.9, p. 85. The fixed domination is only
    needed on the parameter set and on a conull set of fibres. *)
Lemma slice_transverse_integral_limit (R : realType) (P : metricType R) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu) (V : set P) (z : P) (hz : V z)
    (F : P -> X -> R) (J : P -> R) (H : X -> R) :
  is_measure_summable mu (real_total_integrand H) ->
  (forall y, V y -> is_measure_integral mu (real_total_integrand (F y)) (J y)%:E) ->
  (forall y, V y -> measure_almost_everywhere mu [set x | `|F y x| <= H x]) ->
  measure_almost_everywhere mu [set x | forall e : R, 0 < e -> exists r : R,
    0 < r /\ forall y, V y -> mdist y z < r -> `|F y x-F z x| < e] ->
  forall e : R, 0 < e -> exists r : R,
    0 < r /\ forall y, V y -> mdist y z < r -> `|J y-J z| < e.
Proof.
move=> hH hJ hBound hPoint e he.
apply: contrapT=> hNone.
pose r i := ((i.+1%:R : R)^-1)%R.
have hr i : 0 < r i by rewrite /r invr_gt0 ltr0n.
have hBad i : exists y : P, V y /\ mdist y z < r i /\ e <= `|J y-J z|.
  apply: contrapT=> hContra; apply: hNone; exists (r i); split; first exact: hr.
  move=> y hy hDist; rewrite ltNge; apply/negP=> hFar.
  by apply: hContra; exists y.
have [y hy] := choice hBad.
have hIN i := @hJ (y i) (hy i).1.
have hIZ := @hJ z hz.
have hDom i : measure_almost_everywhere mu
    (partial_extended_le_locus (partial_extended_function_absolute_value
      (real_total_integrand (F (y i)))) (real_total_integrand H)).
  apply: (measure_almost_everywhere_mono hm _ (@hBound (y i) (hy i).1))=> x hx.
  exists (`|F (y i) x|)%:E, (H x)%:E; split.
  - exists (F (y i) x)%:E; split; first exact/real_total_integrand_graph.
    by rewrite abse_EFin.
  split; first exact/real_total_integrand_graph.
  by rewrite lee_fin.
have hLim : measure_almost_everywhere mu (partial_extended_convergence_locus
    (fun i => real_total_integrand (F (y i))) (real_total_integrand (F z))).
  apply: (measure_almost_everywhere_mono hm _ hPoint)=> x hx.
  exists (fun i => (F (y i) x)%:E), (F z x)%:E; split.
  - by move=> i; exact/real_total_integrand_graph.
  split; first exact/real_total_integrand_graph.
  apply: (@real_error_extended_order_limit R (fun i => F (y i) x) (F z x))=> d hd.
  have [s [hs hS]] := hx d hd.
  have [N hN] := natural_scaled_reciprocal_tail (@ltr01 R) hs.
  exists N=> i hi.
  have hDist : mdist (y i) z < s.
    apply: lt_trans (hy i).2.1 _.
    have h := (hN i.+1 (leq_trans hi (leqnSn i))).2.
    by rewrite div1r in h.
  exact: (@hS (y i) (hy i).1 hDist).
have [a [b [c [hA [hC [_ [_ hConv]]]]]]] := @measure_bounded_convergence R X mu hm
  (fun i => real_total_integrand (F (y i))) (real_total_integrand (F z)) (real_total_integrand H)
  hH (fun i => (hIN i).1) hIZ.1 hDom hLim.
have eA : a = (fun i => J (y i)).
  by apply: funext=> i; exact: EFin_inj (measure_integral_unique (hA i) (hIN i)).
have eC : c = J z := EFin_inj (measure_integral_unique hC hIZ).
rewrite eA eC in hConv.
have [N hN] := @extended_finite_order_limit_error R (fun i => J (y i)) (J z) e hConv he.
have h := hN N (leqnn N).
by move: h; rewrite ltNge (hy N).2.2.
Qed.
