(** Menne (2012), proof of Lemma 6.1. Combine the exact
    Gilbarg--Trudinger mean-potential inequality on a convex
    domain with the weak order-one convolution estimate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerConvex Hom RealMetricBackground
  EuclideanLebesgueDimensions EuclideanBallVolume RealPower NormClassOneUP BorelFunctionUP TopologicalBorel
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureRestrictionSupport
  AdmissibleDeformationRectifiableRestriction
  BorelRegularMeasureUP EuclideanLebesgueHaar MeasureIntegralUP RestrictedIntegralIdentity SummableRealFunctionUP.
From GT2001 Require Import PotentialMeanMeasurableSubset.
From Menne2012 Require Import InterpolationKernelMeasurability InterpolationWeakPotential.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationSmoothWeakMean.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Local Notation K := (m%:R*euclidean_unit_ball_volume R m).
Local Notation q := ((m%:R:R)/(m%:R-1)).
Variables (U A : set X) (u : X -> R^o) (Du : X -> Hom (R_n R m) R^o) (f : X -> real_line_metric R).
Variables (dmax volume_U volume_A mass_A M C : R).
Local Notation average := (measure_restrict Leb A).
Local Notation mu := (measure_restrict Leb U).
Local Notation measure_mu := (measure_restrict_is_measure measure_Leb U).
Local Notation c := (dmax^+m/(m%:R*volume_A)).
Local Notation centred x := (u x-mass_A/volume_A).
Local Notation potential x := (fun y : X => f y*real_power (N (y-x)) (1-m%:R)).

Theorem menne_6_1_smooth_weak_mean :
  (1 < m)%N -> 0 < dmax -> 0 < volume_A -> open U -> is_inner_convex U ->
  measure_measurable Leb A -> A `<=` U -> (forall x y, U x -> U y -> N (y-x) <= dmax) ->
  is_norm_class_one_field N abs setT u Du -> is_borel_function f -> (forall y, 0 <= f y) ->
  (forall y, U y -> f y <= C) -> (forall y z, U y -> `|Du y z| <= f y*N z) ->
  average setT = volume_A%:E -> mu setT=volume_U%:E ->
  is_measure_integral average (real_total_integrand u) mass_A%:E -> 0 <= M ->
  is_measure_integral mu (real_total_integrand f) M%:E ->
  forall t : R, 0 < t -> (mu [set x | ((2*c)*t < `|centred x|)%R] <= (K*real_power (M/t) q)%:E)%E.
Proof.
move=> dim dmax0 volume0 open_U convex measured_A inside diameter smooth borel_f
  f0 upper derivative area_A area_U mean M0 int_f.
have m0 := ltn_trans (ltn0Sn 0) dim.
have c0 : 0 < c by rewrite divr_gt0 ?exprn_gt0 ?mulr_gt0 ?ltr0n.
have borel_U := open_borel_set open_U.
have measured_U := @borel_regular_borel_measurable R X Leb measure_Leb
  (@euclidean_lebesgue_borel_regular R m) U borel_U.
have finite_U : (Leb U < +oo)%E.
  have h := area_U; by rewrite /measure_restrict setIT in h; rewrite h ltry.
have [near far] := @menne_6_1_convolution_measurable R m U f borel_U borel_f.
apply: (@menne_6_1_weak_mean_potential R m U f (fun x => centred x) c M
  dim c0 M0 f0 measured_U finite_U int_f (fun r _ => near r) (fun r x _ => far r x)).
have on_U := @measure_restrict_almost_everywhere_set R X Leb measure_Leb U.
apply: (@measure_almost_everywhere_mono R X mu measure_mu _ _ _ on_U)=> x Ux v int_v.
have same : (fun y : X => f y*real_power (N (x-y)) (1-m%:R)) = potential x.
  by apply: funext=> y; rewrite -[x-y]opprB inner_normN.
rewrite same in int_v.
have int_potential := (@restricted_integral_zero_extension_iff R X Leb measure_Leb U _ _ measured_U).1 int_v.
exact: (@gt_7_16_measurable_subset_mean_potential R m U A x dmax u Du f volume_A volume_U mass_A v C
  m0 dmax0 volume0 open_U convex Ux measured_A inside (fun y Uy => diameter x y Ux Uy)
  smooth borel_f f0 upper derivative area_A area_U mean int_potential).
Qed.

End InterpolationSmoothWeakMean.
