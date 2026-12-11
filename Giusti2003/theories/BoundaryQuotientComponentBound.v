(** Giusti (2003), Theorem 10.3, p. 353.
    The quadratic-mean bound on a tangential gradient quotient
    gives the same scalar Lebesgue norm bound for each entry. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerMetric InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP NormMetric NormMetricScaleContinuity NormMetricContinuity
  FiniteCoordinates RealMetricBackground EllipticL2 EllipticFrozenProductMeasurable GradientKernelConvolution
  MeasureUP MeasureIntegralUP MeasureIntegralUniqueness MeasureNonnegativeIntegral
  RealTotalCharacteristicBounds SummableRealFunctionUP MeasurableFunctionUP MeasurableTotalBasic
  PartialFunctionUP PartialFunctionBasic BorelFunctionBasic
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpFiniteSeminorm TotalScalarMeasurability
  RealPower RealPowerContinuity.
From GT2001 Require Import PotentialLpHolder.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComponentBound.
Variables (R : realType) (X : choiceType) (m k : nat).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation W := (inner_metric_space hH).
Local Notation T := (real_norm_metric_space GH).
Local Notation S := (real_line_metric R).
Local Notation ST := (real_norm_metric_space (scalar_absolute_value_norm R)).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable P : X -> H.
Hypothesis hP : is_measure_measurable_function mu (partial_function_total (P : X -> W)).
Local Notation L := (total_scalar_lp mu (2:R)%:E).
Local Notation N := (finite_total_scalar_lp_norm mu (2:R)%:E).
Local Notation len := (fun x => NH (P x)).
Local Notation entry i j := (fun x => P x (@coordinate_basis R m i) j).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Lemma giusti_10_3_square_moment_scalar_comparison (f : X -> R) (a K : R) :
  0 <= K -> Int (fun x => len x ^+ 2) a -> a <= K^+2 ->
  is_measure_measurable_function mu (total_scalar_function f) ->
  (forall x, `|f x| <= len x) -> L f /\ N f <= K.
Proof.
move=> hK hA hB hf hDom.
have hOwn := @elliptic_inner_norm_measurable R X mu H _ hH _ hm hP.
have hNorm : continuous (fun z : T => (NH z : ST)).
  apply: (@metric_fixed_lipschitz_continuous R T ST _ 1 ler01)=> u v.
  change (`|NH u-NH v| <= 1*NH (u-v)); rewrite mul1r.
  exact: (@real_norm_change_bound R H NH GH u v).
have hLen := @measurable_total_borel_postcomposition R X T ST mu hm P _ hOwn
  (continuous_borel_function hNorm).
have hAE := @real_total_nonnegative_almost R X mu hm (fun x => len x ^+ 2) (fun _ => sqr_ge0 _).
have [hI hNN] := @nonnegative_measurable_function_integral R X mu hm _ hA.1 hAE.
have ha : 0 <= a by move: hNN; rewrite (measure_integral_unique hI hA) lee_fin.
have he : (fun x => real_power `|len x| 2) = (fun x => len x ^+ 2).
  apply: funext=> x; rewrite (ger0_norm (inner_norm_nonnegative hH (P x))).
  exact: (@real_power_two R (len x) (inner_norm_nonnegative hH (P x))).
have hPow : Int (fun x => real_power `|len x| 2) a by rewrite he.
have h2 : (1:R) <= 2 by rewrite ler1n.
have [hLp hN] := @gt_scalar_lp_of_power R X mu hm 2 len a h2 ha hLen hPow.
have hAbs x : `|f x| <= `|len x|.
  by rewrite (ger0_norm (inner_norm_nonnegative hH (P x))); exact: hDom x.
have hF := @total_scalar_lp_domination R X mu hm (2:R)%:E len f hLp hf hAbs.
split=> //.
apply: le_trans (@finite_total_scalar_lp_norm_order R X mu hm (2:R)%:E f len hF hLp hAbs) _.
rewrite hN.
have hEx : 0 < (2:R)^-1 by rewrite invr_gt0 ltr0n.
apply: le_trans (@real_power_monotone R a (K^+2) (2:R)^-1 ha hB hEx) _.
by rewrite -div1r real_power_square_half ?ltr01 // real_power_one_exponent.
Qed.

Theorem giusti_10_3_square_moment_entry_bound (a K : R) (i : 'I_m) (j : 'I_k) :
  0 <= K -> Int (fun x => len x ^+ 2) a -> a <= K^+2 -> L (entry i j) /\ N (entry i j) <= K.
Proof.
move=> hK hA hB.
apply: (@giusti_10_3_square_moment_scalar_comparison (entry i j) a K hK hA hB).
- apply: (@real_total_scalar_measurable R X mu hm).
  exact: (@measurable_total_borel_postcomposition R X W S mu hm P _ hP
    (continuous_borel_function (@elliptic_hom_entry_continuous R m k i j))).
move=> x; exact: (@hom_entry_le_norm R m k (P x) i j).
Qed.
End ComponentBound.
