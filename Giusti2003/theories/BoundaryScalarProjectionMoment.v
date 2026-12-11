(** Giusti (2003), section 8.5 and Theorem 10.3. Taking a scalar
    component of a field preserves square summability, with the
    ordinary component bound by the Euclidean or Hilbert norm. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import InnerMetric InnerNorm InnerProductUP InnerNormInequalities
  HilbertFormCompactness RealNormUP NormMetric Hom NormMetricScaleContinuity
  MeasureUP MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP
  PartialFunctionBasic MeasurableTotalBasic RealMetricBackground BorelFunctionBasic
  VectorDaniellPairingMeasurability RadialHolderExtensionPolar
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarMeasurability RealPower RealPowerNaturalHausdorff
  MeasurableNormedFunctionUP MeasurableNormPower MeasurableGraphEquivalence ExtendedRealOrderTopology MeasureLpNormUP PartialNormPower.
From GT2001 Require Import PotentialLpHolder.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryScalarProjectionMoment.
Variables (R : realType) (E : choiceType) (V : lmodType R).
Variable dot : V -> V -> R.
Hypothesis hDot : is_inner_product dot.
Local Notation N := (inner_norm hDot).
Local Notation T := (inner_metric_space hDot).
Local Notation S := (real_line_metric R).
Local Notation ST := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Variable p : V -> R^o.
Hypotheses (hP : linear p) (hBound : forall x, `|p x| <= N x).
Local Notation M f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).

Lemma giusti_10_3_scalar_projection_measurable (f : E -> V) :
  M f -> is_measure_measurable_function mu (total_scalar_function (fun x => p (f x))).
Proof.
move=> hf.
pose P := @HomMap R V R^o p (introT (asboolP _) hP).
have hps x y : P (x-y) = P x-P y := linearB (hom_as_linear P) x y.
have hp : continuous (fun q : T => (p q : S)).
  apply: (@metric_fixed_lipschitz_continuous R T S _ 1 ler01)=> u v.
  rewrite inner_metric_distanceE real_line_metric_distanceE mul1r.
  change (`|P u-P v| <= N (u-v)).
  by rewrite -hps; exact: hBound (u-v).
apply: (@real_total_scalar_measurable R E mu hm).
exact: (@measurable_total_borel_postcomposition R E T S mu hm f _ hf (continuous_borel_function hp)).
Qed.

Lemma giusti_10_3_scalar_projection_square_measurable (f : E -> V) :
  M f -> is_measure_measurable_function mu (real_total_integrand (fun x => (p (f x))^+2)).
Proof.
move=> hf.
have hM := giusti_10_3_scalar_projection_measurable hf.
have h := @measurable_norm_positive_power R E R^o (fun z => `|z|)
  (@scalar_absolute_value_norm R) mu hm 2 (total_scalar_function (fun x => p (f x))) (ltr0n R 2) hM.
apply: (@measurable_function_graph_equivalent R E (extended_real_line R) mu _ _ _ h)=> x z.
rewrite real_total_integrand_graph /partial_norm_power /=.
have ePower : real_power `|(p (f x))| 2 = (p (f x))^+2.
  by rewrite real_power_natural_exponent ?normr_ge0 // -normrX (ger0_norm (sqr_ge0 _)).
split.
- by move=> [y [hy hz]]; change (p (f x) = y) in hy; rewrite -hy ePower in hz.
by move=> hz; exists (p (f x)); rewrite ePower.
Qed.

Theorem giusti_10_3_scalar_projection_square (f : E -> V) a :
  M f -> I (fun x => (N (f x))^+2) a ->
  exists b, I (fun x => (p (f x))^+2) b /\
    0 <= b <= a /\ total_scalar_lp mu (2:R)%:E (fun x => p (f x)).
Proof.
move=> hf ha.
have hM := giusti_10_3_scalar_projection_measurable hf.
have hS := giusti_10_3_scalar_projection_square_measurable hf.
have hI : exists b, I (fun x => (p (f x))^+2) b /\ `|b| <= a.
  apply: (@real_total_dominated_integral R E mu hm _ _ _ hS ha)=> x.
  rewrite normrX.
  by rewrite (ler_sqr (normr_ge0 _) (inner_norm_nonnegative hDot _)); exact: hBound.
have [b [hb hB]] := hI.
have hNonneg := @total_integral_nonnegative R E mu _ _ hm (fun x => sqr_ge0 (p (f x))) hb.
have h0 : 0 <= b by move: hNonneg; rewrite lee_fin.
have ePower : (fun x => real_power (`|p (f x)|) 2) = fun x => (p (f x))^+2.
  by apply: funext=> x; rewrite real_power_natural_exponent ?normr_ge0 // -normrX (ger0_norm (sqr_ge0 _)).
have hPow : I (fun x => real_power (`|p (f x)|) 2) b by rewrite ePower.
have [hLP _] := @gt_scalar_lp_of_power R E mu hm 2 (fun x => p (f x)) b
  ltac:(by rewrite ler1n) h0 hM hPow.
exists b; split=> //.
by rewrite h0 (le_trans (ler_norm b) hB).
Qed.
End BoundaryScalarProjectionMoment.
