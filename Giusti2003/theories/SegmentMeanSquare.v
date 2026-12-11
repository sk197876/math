(** Giusti (2003), Lemma 8.1, p. 264. At exponent two the Hölder
    step bounds the square of the integral mean by the mean square
    on a unit interval. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealMetricBackground RealNormUP NormMetric LocalUniquenessExample
  NormClassZeroWhole NormPowerScalar SegmentAverage StieltjesLebesgueInduced
  NormedStieltjesLaws LebesgueContinuousDegenerateIntegral
  LebesgueScalarMeasure LebesgueCharacteristicQuotients BorelRegularMeasureUP
  ContinuousDerivativeMeasurable MeasureUP MeasureBasic MeasureRestriction
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  MeasureIntegralComparison MeasureIntegralAbsolute SummableRealFunctionUP
  PartialAbsolutePartsGraph PartialFunctionUP PartialFunctionBasic
  RealTotalCharacteristicBounds RestrictedIntegralIdentity RestrictedFunctionMeasurability
  LatticeL1ApproximationLaws MeasurableFunctionUP SobolevSquareIntegral.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SegmentMeanSquare.
Variable R : realType.
Local Notation L := (real_line_metric R).
Local Notation N := (fun x : R^o => `|x|).
Local Notation hN := (@scalar_absolute_value_norm R).
Local Notation S := (real_norm_metric_space hN).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation hLeb := (lebesgue_scalar_is_measure R).
Local Notation I := (`[0,1] : set L).
Local Notation mu := (measure_restrict Leb I).
Local Notation hMu := (measure_restrict_is_measure hLeb I).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Lemma giusti_8_1_segment_mean_integral (g : L -> L) :
  continuous g -> Int g (segment_average g).
Proof.
move=> hg.
have hNorm : continuous (fun x : S => (g x : S)).
  move=> x.
  apply: (@continuous_comp [the topologicalType of S] [the topologicalType of L]
    [the topologicalType of S] (fun z : S => (z : L)) (fun z : L => (g z : S)) x).
  - exact: (@scalar_norm_to_line_continuous R x).
  exact: (@continuous_comp [the topologicalType of L] [the topologicalType of L]
    [the topologicalType of S] g (fun z : L => (z : S)) (x : L)
    (hg (x : L)) (@scalar_line_to_norm_continuous R (g x))).
have h0 := @norm_continuous_whole_class_zero R R^o R^o N N hN hN g hNorm.
have hReg : segment_regular g by exists setT; split=> //.
have hRS := @normed_stieltjes_scalar_agreement R g (fun t : R => t) 0 1
  (@identity_locally_finite_variation R) hg (@ler01 R).
have e := @segment_average_unique R g _ hReg hRS.
have hI := @lebesgue_continuous_segment_integral_including_diagonal R g 0 1 hg (@ler01 R).
rewrite e.
exact: (@restricted_integral_zero_extension_iff R L Leb hLeb I _ _
  (@lebesgue_closed_test_interval_measurable R 0 1)).2 hI.
Qed.

Theorem giusti_8_1_segment_mean_square (g : L -> L) :
  continuous g -> continuous (fun t : L => ((g t)^+2 : L)) ->
  continuous (fun t : L => (`|g t| : S)) ->
  (segment_average g)^+2 <= segment_average (fun t => (g t)^+2).
Proof.
move=> hg hsq hAbs.
pose c := segment_average g.
pose b := segment_average (fun t => (g t)^+2).
have hI := @giusti_8_1_segment_mean_integral g hg.
have hB := @giusti_8_1_segment_mean_integral (fun t => (g t)^+2) hsq.
have h0B : 0 <= b.
  rewrite -lee_fin; apply: (@measure_integral_monotone R L mu hMu _ _ _ _
    (@real_total_zero_integral R L mu hMu) hB).
  exact: (@real_total_pointwise_order_almost R L mu hMu _ _ (fun x => sqr_ge0 (g x))).
have hMass : mu setT = (1:R)%:E.
  by rewrite /measure_restrict setIT lebesgue_scalar_segment ?ler01 // subr0.
have hMeas0 := @continuous_map_measure_measurable R [the topologicalType of L]
  [the topologicalType of S] Leb
  (fun t : L => (`|g t| : S)) hLeb (@lebesgue_scalar_borel_regular R) hAbs.
have hMeas := @measurable_function_for_restricted_measure R L S Leb hLeb I _ hMeas0.
have hBSq : Int (fun t => `|g t| ^+2) b.
  have e : (fun t => `|g t| ^+2) = fun t => (g t)^+2.
    by apply: funext=> t; rewrite -normrX (ger0_norm (sqr_ge0 _)).
  by rewrite e.
have [a [hA /andP [ha hAUp]]] := @sobolev_finite_measure_schwarz R L mu hMu 1 b
  (fun t => `|g t|) hMass h0B (fun t => normr_ge0 (g t)) hMeas hBSq.
have hAbsI : is_measure_integral mu
  (partial_extended_function_absolute_value (real_total_integrand g)) a%:E.
  apply: (@measure_integral_graph_equivalent R L mu _ _ _ _ hA)=> t z.
  rewrite real_total_integrand_graph; split.
  - move=> <-; exists (g t)%:E; split; first by apply/real_total_integrand_graph.
    by rewrite abse_EFin.
  move=> [w [hw hz]]; move/real_total_integrand_graph: hw => <- in hz.
  by rewrite abse_EFin in hz.
have [a' [hAI hAbsB]] := @measure_integral_absolute_bound R L mu hMu _ _ hI.
rewrite (measure_integral_unique hAI hAbsI) abse_EFin lee_fin in hAbsB.
rewrite sqrtr1 mul1r in hAUp.
have hPos : 0 <= Num.sqrt b := sqrtr_ge0 b.
have h := le_trans hAbsB hAUp.
change (c^+2 <= b).
have hC : `|c| ^+2 <= (Num.sqrt b)^+2.
  by rewrite (@ler_pXn2r _ 2) ?nnegrE ?normr_ge0 ?hPos.
by rewrite -normrX (ger0_norm (sqr_ge0 c)) (sqr_sqrtr h0B) in hC.
Qed.
End SegmentMeanSquare.
