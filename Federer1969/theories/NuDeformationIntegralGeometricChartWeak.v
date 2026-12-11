(** Federer (1969), 4.2.13, p. 410, modulo nu in 4.2.26, p. 431.
    The proper rotation-dilation chart transports weak convergence
    on compact continuous tests and actual compact carriers. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealMetricBackground GrassmannAbbreviations
  EuclideanInnerProduct InnerMetric IsotropyGroupTopology ProperMapUP
  CompactSupportFunctionUP SummableRealFunctionUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasurePushforward
  MeasureIntegralUP
  RadonMeasureUP RadonBorelRegularity ContinuousRealIntegrandMeasurable
  RadonWeightedPushforwardIntegral NuDeformationWeightedConvergenceApprox.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricChartWeak.
Variable R : realType.
Variable n : nat.
Local Notation ET := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Kc := (@compactly_supported_continuous_functions R ET).
Variable f : ET -> ET.
Hypothesis hf : continuous f.
Hypothesis hProp : is_proper_map f.

(** Source for [nu_deformation_integral_geometric_chart_test]:
    a proper chart pulls each compact continuous test of Federer
    2.5.19, p. 113, to a compact continuous test. *)
Lemma nu_deformation_integral_geometric_chart_test (g : ET -> R) :
  Kc g -> Kc (fun x => g (f x)).
Proof.
move=> [hg hgK]; split.
  move=> x.
  exact (@continuous_comp ET ET (real_line_metric R) f g x
    (@hf x) (@hg (f x))).
pose B := f @^-1` real_function_support g.
have hB : compact B := @hProp _ hgK.
have hBC : closed B := compact_closed (@metric_hausdorff R ET) hB.
have hS : real_function_support (fun x => g (f x)) `<=` B.
  have hSub : [set x : ET | g (f x) <> 0] `<=` B.
    by move=> x hx; apply: subset_closure; exact: hx.
  move=> x hx; apply: hBC.
  exact: (@closureS ET _ B hSub x hx).
have hSC : closed (real_function_support (fun x => g (f x))).
  exact: closed_closure.
have eS : B `&` real_function_support (fun x => g (f x)) =
    real_function_support (fun x => g (f x)).
  apply/seteqP; split=> [x [_ hx] | x hx] //; split=> //.
  exact: hS.
rewrite -eS; exact: compact_closedI hB hSC.
Qed.

(** Source for [nu_deformation_integral_geometric_chart_weak]:
    the weak convergence on compact continuous tests in Federer
    4.2.26, p. 427, persists under the proper chart used in 4.2.13,
    p. 410, by the pushforward integral of 2.4.18, p. 90. *)
Lemma nu_deformation_integral_geometric_chart_weak
    (rho : nat -> set ET -> \bar R) (mu : set ET -> \bar R) :
  (forall i, is_measure (rho i) /\ is_radon_measure (rho i)) ->
  is_measure mu -> is_radon_measure mu ->
  nu_deformation_compact_measure_limit rho mu ->
  nu_deformation_compact_measure_limit (fun i => measure_pushforward f (rho i))
    (measure_pushforward f mu).
Proof.
move=> hR hm hr hWeak g hg.
have hgF := nu_deformation_integral_geometric_chart_test hg.
have [v [b [hV [hB hLim]]]] := hWeak _ hgF.
have hPull (nu : set ET -> \bar R) (hn : is_measure nu)
    (hnR : is_radon_measure nu) c :
  is_measure_integral nu (real_total_integrand (fun x => g (f x))) c ->
  is_measure_integral (measure_pushforward f nu) (real_total_integrand g) c.
  move=> hI.
  have hMeas := continuous_real_integrand_measurable hn
    (radon_borel_regular hn hnR) hgF.1.
  exact: (@real_total_pushforward_integral_iff R ET ET nu hn f g hMeas c).1 hI.
exists v,b; split.
  by move=> i; exact: (hPull _ (hR i).1 (hR i).2 _ (hV i)).
by split=> //; exact: hPull mu hm hr _ hB.
Qed.
End NuGeometricChartWeak.

(** Source for [nu_deformation_integral_geometric_chart_carried]:
    the proper chart maps the compact carrier of the limit in
    Federer 4.2.26, p. 427, to the actual compact chart image. *)
Lemma nu_deformation_integral_geometric_chart_carried (R : realType)
    (X Y : choiceType) (f : X -> Y) (mu : set X -> \bar R) (K : set X) :
  is_measure mu -> measure_almost_everywhere mu K ->
  measure_almost_everywhere (measure_pushforward f mu) (f @` K).
Proof.
move=> hm hK.
rewrite /measure_almost_everywhere /measure_pushforward.
apply: (measure_null_subset hm _ hK) => x hx hKx.
by apply: hx; exists x.
Qed.
