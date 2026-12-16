(** Gilbarg and Trudinger (2001), Lemma 7.16. Use a measurable
    averaging subset in the convex-domain estimate for Menne 6.1. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerConvex Hom
  EuclideanLebesgueDimensions EuclideanLebesgueHaar RealMetricBackground NormClassOneUP BorelFunctionUP
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral MeasureNullModification
  SummableRealFunctionUP BorelRegularSandwich RealPower.
From GT2001 Require Import PotentialMeanSubsetEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanMeasurableSubset.
Variables (R : realType) (n : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation abs := (fun z : R^o => `|z|).
Variables (U A : set X) (x : X) (dmax : R).
Variables (u : X -> R^o) (Du : X -> Hom X R^o) (f : X -> real_line_metric R).
Local Notation area := (measure_restrict Leb U).
Local Notation avg := (measure_restrict Leb A).

Theorem gt_7_16_measurable_subset_mean_potential (v vu a b B : R) :
  (0 < n)%N -> 0 < dmax -> 0 < v -> open U -> is_inner_convex U -> U x ->
  measure_measurable Leb A -> A `<=` U -> (forall y, U y -> N (y-x) <= dmax) ->
  is_norm_class_one_field N abs setT u Du ->
  is_borel_function f -> (forall y, 0 <= f y) -> (forall y, U y -> f y <= B) ->
  (forall y z, U y -> `|Du y z| <= f y*N z) ->
  avg setT = v%:E -> area setT = vu%:E -> is_measure_integral avg (real_total_integrand u) a%:E ->
  is_measure_subset_integral Leb U (real_total_integrand (fun y : X =>
    f y*real_power (N (y-x)) (1-n%:R))) b%:E ->
  `|u x-a/v| <= (dmax^+n/(n%:R*v))*b.
Proof.
move=> dim dmax0 v0 open_U convex Ux measured_A A_U diameter smooth borel_f
  f0 upper derivative volume domain_volume I_A I_potential.
have measure_Leb := euclidean_lebesgue_is_measure R n.
have volume_A : Leb A = v%:E by move: volume; rewrite /measure_restrict setIT.
have finite_A : (Leb A < +oo)%E by rewrite volume_A ltry.
have [C [D [borel_C [_ [C_A [A_D missing]]]]]] := @borel_regular_finite_sandwich R X Leb measure_Leb
  (@euclidean_lebesgue_borel_regular R n) A measured_A finite_A.
have same : measure_restrict Leb C = avg.
  apply: funext=> S; rewrite /measure_restrict.
  apply: (@measure_null_modification_value R X Leb measure_Leb (C `&` S) (A `&` S) (D `\` C) missing).
  move=> y outside; split; first by move=> [Cy Sy]; split; [exact: C_A y Cy|exact Sy].
  move=> [Ay Sy]; split=> //.
  case: (pselect (C y))=> // not_C.
  exfalso; exact: outside (conj (A_D y Ay) not_C).
apply: (@gt_7_16_subset_mean_potential R n U C x dmax u Du f v vu a b B
  dim dmax0 v0 open_U convex Ux borel_C (subset_trans C_A A_U) diameter smooth borel_f f0 upper derivative).
- by rewrite same.
- exact domain_volume.
- by rewrite same.
exact I_potential.
Qed.

End MeanMeasurableSubset.
