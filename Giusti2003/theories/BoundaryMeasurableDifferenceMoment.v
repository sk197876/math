(** Giusti (2003), section 8.4, pp. 262–274, and Proposition
    10.1, p. 351. Tangential difference quotients at a fixed
    step act on measurable quadratic-mean fields. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  FiniteCoordinates InnerProductUP InnerNorm HilbertFormCompactness RealNormUP NormMetric
  NormMetricScaleContinuity DifferenceQuotientBasics
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP MeasurableTotalBasic BorelFunctionBasic
  VectorDaniellHypotheses RadialHolderExtensionPolar EllipticL2.
From Giusti2003 Require Import TangentialDifferenceSquareBound.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryMeasurableDifferenceMoment.
Variables (R : realType) (n : nat) (V : lmodType R).
Variable dot : V -> V -> R.
Hypothesis hDot : is_inner_product dot.
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation E := (inner_metric_space hX).
Local Notation NH := (inner_norm hDot).
Local Notation GH := (inner_norm_real_norm hDot).
Local Notation HN := (real_norm_metric_space GH).
Local Notation HT := (inner_metric_space hDot).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation mu := (measure_restrict Leb half).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R n.+1) half).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation MH f := (@is_measure_measurable_function R E [the topologicalType of HT]
  mu (partial_function_total (f : E -> HT))).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Hypothesis hSep : is_separable_normed_space GH.
Variables (e : E) (t : R).
Hypothesis hE : normal e = 0.
Local Notation Q f := (difference_quotient_dir f e t).

Theorem giusti_8_1_tangential_measurable_difference_moment (f : E -> V) a :
  MH f -> I (SqH f) a ->
  MH (Q f) /\ exists b, I (SqH (Q f)) b /\ 0 <= b <= 8*(t^-1)^+2*a.
Proof.
move=> hf ha.
have hF := @elliptic_inner_norm_measurable R E mu V dot hDot (partial_function_total (f : E -> HT)) hm hf.
have h := @giusti_8_1_tangential_difference_measurable R n V NH GH hSep e hE t f hF.
split.
- have hId : continuous (fun p : HN => (p : HT)).
    apply: (@metric_fixed_lipschitz_continuous R HN HT _ 1 ler01)=> p q.
    by rewrite inner_metric_distanceE real_norm_metric_distanceE mul1r.
  exact: (@measurable_total_borel_postcomposition R E HN HT mu hm _ _ h.1 (continuous_borel_function hId)).
have [b [hb hB]] := @giusti_8_1_tangential_difference_square_bound R n V NH GH hSep e hE t f a hF ha.
have h0 := @total_integral_nonnegative R E mu _ _ hm (fun x => sqr_ge0 (NH (Q f x))) hb.
rewrite lee_fin in h0.
exists b; split=> //.
by rewrite h0 (le_trans (ler_norm b) hB).
Qed.
End BoundaryMeasurableDifferenceMoment.
