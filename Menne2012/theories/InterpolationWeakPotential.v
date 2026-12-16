(** Menne (2012), proof of Lemma 6.1 at zeta = 1. Apply
    O'Neil's weak convolution estimate to the order-one
    potential in Gilbarg--Trudinger 7.16. The scalar c is
    the coefficient of that potential in the mean estimate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import EuclideanInnerProduct InnerMetric InnerNorm EuclideanLebesgueDimensions EuclideanBallVolume
  RealPower RealPowerDivision EssentialKernelRadialPowerIntegral MeasureUP MeasureBasic MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic MeasureAlmostSubsetBound MeasureIntegralUP MeasurableFunctionUP
  MeasureNonnegativeZero MeasureConullZeroIntegral RealTotalCharacteristicBounds PartialFunctionUP
  ProductMeasure SummableRealFunctionUP.
From ONeil1963 Require Import DistributionRearrangement EuclideanOrderOneWeakConvolution.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationWeakPotential.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation kernel x := (real_power (inner_norm IP x) (1-m%:R)).
Local Notation near r := (@essential_kernel_ball_power_integrand R m (1-m%:R) r).
Local Notation K := (m%:R*euclidean_unit_ball_volume R m).
Local Notation q := (m%:R/(m%:R-1)).
Variables (U : set X) (f u : X -> R) (c M : R).
Local Notation mu := (measure_restrict Leb U).
Local Notation measure_mu := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) U).
Local Notation nu := (product_measure measure_mu measure_mu).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation convolution x v := (Int (fun y : X => f y*kernel (x-y)) v).

Theorem menne_6_1_weak_mean_potential :
  (1 < m)%N -> 0 < c -> 0 <= M -> (forall y, 0 <= f y) ->
  measure_measurable Leb U -> (Leb U < +oo)%E -> Int f M ->
  (forall r, 0 < r -> is_measure_measurable_function nu
    (real_total_integrand (fun p : X*X => f p.2*near r (p.1-p.2)))) ->
  (forall r x, 0 < r -> is_measure_measurable_function mu
    (real_total_integrand (fun y : X => f y*(kernel (x-y)-near r (x-y))))) ->
  measure_almost_everywhere mu [set x | forall v : R, convolution x v -> `|u x| <= c*v] ->
  forall t : R, 0 < t -> (mu [set x | ((2*c)*t < `|u x|)%R] <= (K*real_power (M/t) q)%:E)%E.
Proof.
move=> dim c0 M0 f0 measured_U finite_U integral_f measured_near measured_far compare t t0.
case: (eqVneq M 0) M0 integral_f=> [->|nonzero] M0 integral_f.
- have zero_f := @nonnegative_integral_zero_almost_equal R X mu measure_mu _ integral_f
    (@real_total_nonnegative_almost R X mu measure_mu f f0).
  have zero_convolution x : convolution x 0.
    apply: (@measure_almost_zero_integral R X mu measure_mu).
    apply: (@measure_almost_everywhere_mono R X mu measure_mu _ _ _ zero_f)=> y [z [value zero]].
    change (0%E = z) in zero.
    rewrite real_total_integrand_graph -zero in value.
    change (partial_function_graph (real_total_integrand (fun y : X => f y*kernel (x-y))) y 0%E).
    by rewrite real_total_integrand_graph (EFin_inj value) mul0r.
  have threshold0 : 0 < (2*c)*t by rewrite !mulr_gt0 ?ltr0n.
  have bound0 : (0 <= (K*real_power (0/t) q)%:E)%E.
    by rewrite lee_fin !mulr_ge0 ?real_power_nonnegative ?ler0n //; exact: ltW (euclidean_unit_ball_volumeE R m).2.
  apply: le_trans _ bound0.
  rewrite -[leRHS](measure_empty measure_mu).
  apply: (@measure_almost_subset_bound R X mu measure_mu).
  apply: (@measure_almost_everywhere_mono R X mu measure_mu _ _ _ compare)=> x hx above.
  have bound := hx 0 (zero_convolution x).
  by rewrite mulr0 in bound; move: (lt_le_trans threshold0 (le_trans (ltW above) bound)); rewrite ltxx.
have positive_M : 0 < M by rewrite lt_def nonzero M0.
have [h [h0 [integral_h weak]]] := @oneil_2_6_actual_order_one_weak_convolution R m U f M
  dim positive_M f0 measured_U finite_U integral_f measured_near measured_far.
apply: le_trans _ (weak t t0).
apply: (@measure_almost_subset_bound R X mu measure_mu).
apply: (@measure_almost_everywhere_mono R X mu measure_mu _ _ _
  (measure_almost_everywhere_and measure_mu compare integral_h)).
move=> x [point section] hx.
have bound := point (h x) section.
have strict := lt_le_trans hx bound.
change (is_true ((2*c)*t < c*h x)) in strict.
have same : (2*c)*t = c*(2*t) by ring.
rewrite same ltr_pM2l // in strict.
by change (is_true (2*t < `|h x|)); rewrite (ger0_norm (h0 x)).
Qed.

End InterpolationWeakPotential.

Section InterpolationWeakLevel.
Variables (R : realType) (q K M c t mass : R).

Lemma menne_6_1_weak_level_bound :
  0 < q -> 0 <= K -> 0 <= M -> 0 <= c -> 0 < t -> 0 <= mass ->
  mass <= K*real_power (M/t) q ->
  (2*c*t)*real_power mass q^-1 <= (2*c*real_power K q^-1)*M.
Proof.
move=> q0 K0 M0 c0 t0 mass0 weak.
have invq0 : 0 < q^-1 by rewrite invr_gt0.
have quotient0 := divr_ge0 M0 (ltW t0).
have rooted := @real_power_monotone R mass _ q^-1 mass0 weak invq0.
rewrite (@real_power_product R K _ q^-1 K0 (real_power_nonnegative _ _))
  (@real_power_root_cancel R _ q quotient0 q0) in rooted.
have c2 := mulr_ge0 (@ler0n R 2) c0.
have h := @ler_wpM2l R (2*c*t) (mulr_ge0 c2 (ltW t0)) _ _ rooted.
have factor : (2*c*t)*(real_power K q^-1*(M/t)) = (2*c*real_power K q^-1)*M.
  field; by rewrite gt_eqF.
by rewrite factor in h.
Qed.

End InterpolationWeakLevel.
