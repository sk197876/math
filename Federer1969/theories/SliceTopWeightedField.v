(** Federer (1969), 4.3.3, p. 440: multiplying the summable density
    of a top current by a bounded scalar test coefficient gives a
    compact summable density with its literal point values. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentCoefficientNorms CurrentMeasurableProductCoefficients
  EuclideanLebesgueDimensions RealMetricBackground MeasureUP MeasureIntegralUP
  MeasurableFunctionUP MeasurableScalarVectorProduct PartialFunctionUP
  PartialFunctionBasic PartialFunctionExtensionUP MeasureLpNorm
  CompactSummableFieldSealed CompactSummableFieldLaws CompactSummableFieldIntegral
  CompactSummableFieldRepresentation SummableRealFunctionUP SummableRealArithmetic
  TotalVectorNormIntegrability VectorDaniellPairingMeasurability.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [slice_top_weighted_field]: the compact summable top
    density after multiplication by the scalar test form in Federer
    4.3.3, p. 440. The field is represented with the same values at
    every point and can be used in the ball quotient of 4.3.1. *)
Lemma slice_top_weighted_field (R : realType) (h2 : (1 + 1 : R) != 0) n
    (w : R_n R n -> R) (M : R) :
  let X := real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n)) in
  let V := exterior_power (R_n R n) n in
  let N := @current_vector_mass R h2 n n in
  let hN := @current_vector_mass_real_norm R h2 n n in
  let Leb := @euclidean_lebesgue_measure R n in
  let hLeb := euclidean_lebesgue_is_measure R n in
  let W := @CompactSummableField.space R X V N hN Leb hLeb in
  let val := @compact_summable_field_value R X V N hN Leb hLeb in
  forall f : W, 0 <= M ->
  (forall x, `|w x| <= M) ->
  is_measure_measurable_function Leb
    (partial_function_total (fun x : X => (w x : real_line_metric R))) ->
  exists g : W, forall x, val g x = w x *: val f x.
Proof.
move=> X V N hN Leb hLeb W val f hM hw hMeas.
pose v x := w x *: val f x.
have hSep := @current_vector_coefficient_separable R h2 n n.
have hF := @compact_summable_field_measurable R X V N hN Leb hLeb f.
have hV := @measurable_scalar_vector_product R X V N hN Leb hLeb w
  (val f) hSep hMeas hF.1.
have hSize := @compact_summable_field_size_integral R X V N hN Leb hLeb f.
have hMajorant := @real_total_integral_scale R X Leb hLeb
  (fun x => N (val f x)) _ M hSize.
have hNorm := @total_vector_norm_integrand_measurable R X V N hN
  Leb hLeb v hV.
have hDom x : `|N (v x)| <= M * N (val f x).
  rewrite (ger0_norm (real_seminorm_nonnegative hN.1 (v x)))
    /v (real_seminorm_scale hN.1 (w x) (val f x)).
  exact: (ler_wpM2r (real_seminorm_nonnegative hN.1 (val f x)) (hw x)).
have [a [ha _]] := real_total_dominated_integral hLeb hNorm hMajorant hDom.
have hLone := @total_vector_lone_from_norm_integral R X V N hN
  Leb hLeb v a hSep hV ha.
have [K [hK hOff]] := @compact_summable_field_compact R X V N hN Leb hLeb f.
have hVOff x y : partial_function_graph
    (partial_function_total (fun x : X => (v x : real_norm_metric_space hN)))
    x y -> ~ K x -> y = 0.
  move=> hy hx; change (v x = y) in hy.
  rewrite -hy; change (w x *: val f x = 0).
  have hZero : val f x = 0 := hOff x hx.
  by rewrite hZero scaler0.
have [g [hExt _]] := @compact_summable_partial_field_representative
  R X V N hN Leb hLeb
  (partial_function_total (fun x : X => (v x : real_norm_metric_space hN)))
  hLone.2.1 hLone.2.2.1 K hK hVOff.
exists g=> x; exact: (hExt x (v x) erefl).
Qed.
