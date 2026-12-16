(** Menne (2012), proof of Lemma 6.3, p. 38, when m = 2,
    zeta = xi = 1 and q = s = 2. Apply the scalar endpoint
    estimate on a convex patch and insert the Hölder factor. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume
  InnerMetric InnerNorm InnerConvex HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarPairing RealPower.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Menne2012 Require Import InterpolationEndpointPatch InterpolationFiniteMeasureHolder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationEndpointLtwoPatch.
Variable R : realType.
Local Notation IP := (@euclidean_inner_productP R 2).
Local Notation X := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation Y := (real_norm_metric_space (inner_norm_real_norm IP)).
Local Notation Leb := (@euclidean_lebesgue_measure R 2).
Local Notation LM := (@euclidean_lebesgue_is_measure R 2).
Variables (U A : set X) (u f : X -> R) (w : 'I_2 -> X -> R).
Hypothesis interior_U : forall x, U x -> norm_domain_interior NX (U : set Y) x.
Local Notation mu := (measure_restrict Leb U).
Local Notation avg := (measure_restrict Leb A).
Local Notation measure_mu := (measure_restrict_is_measure LM U).
Local Notation measure_avg := (measure_restrict_is_measure LM A).
Local Notation L mu p := (total_scalar_lp mu (p:R)%:E).
Local Notation N mu p := (finite_total_scalar_lp_norm mu (p:R)%:E).
Local Notation W w x := ([ffun j : 'I_2 => w j x] : X).
Local Notation K := (2*euclidean_unit_ball_volume R 2).
Local Notation Gamma := ((64*real_power K (2:R)^-1+4*real_power (2*K) (2:R)^-1)/2).

Theorem menne_6_3_ltwo_scalar_endpoint_patch (dmax volume_U volume_A a M : R) :
  0 < dmax -> 0 < volume_A -> 0 < volume_U -> 0 <= M -> open U -> is_inner_convex U ->
  measure_measurable Leb A -> A `<=` U -> (forall x y, U x -> U y -> NX (y-x) <= dmax) ->
  L mu 1 u -> L avg 1 u -> L mu 2 f -> (forall x, `|u x| <= M) ->
  (forall x, 0 <= f x) -> (forall x, U x -> NX (W w x) <= f x) ->
  (forall j, @has_weak_derivative R 2 (U : set Y) interior_U 1%N (gt_one_coordinate_multiindex j) u (w j)) ->
  avg setT = volume_A%:E -> mu setT=volume_U%:E -> is_measure_integral avg (real_total_integrand u) a%:E ->
  L mu 2 u /\ N mu 2 u <=
    (Gamma*dmax^+2/volume_A)*(real_power volume_U (1^-1-(2:R)^-1)*N mu 2 f) +
    (real_power volume_U (2:R)^-1/volume_A)*N avg 1 u.
Proof.
move=> diam0 va0 vu0 M0 open_U convex measured_A AU diameter Lu LuA Lf2 bounded f0 grad weak area_A area_U mean.
have one_two : (1:R) < 2 by rewrite ltr1n.
have [Lf1 f_bound] := @menne_6_3_finite_measure_holder R X mu volume_U 1 2 f measure_mu vu0 area_U (lexx _) one_two Lf2.
have absolute := @total_scalar_lone_absolute_integral R X avg measure_avg u LuA.
have patch := @menne_6_3_lone_scalar_patch R 2 U A u f w interior_U
  dmax volume_U volume_A a (N avg 1 u) M (ltnSn 1) diam0 va0 vu0 M0 open_U convex measured_A AU diameter
  Lu Lf1 bounded f0 grad weak area_A area_U mean absolute.
have exponent : ((2%:R:R)/(2%:R-1)) = 2.
  have -> : (2%:R:R) - 1 = 1 by ring.
  by rewrite divr1.
rewrite exponent in patch.
have Gamma0 : 0 <= Gamma.
  exact: (divr_ge0 (addr_ge0 (mulr_ge0 (ler0n R 64) (real_power_nonnegative _ _))
    (mulr_ge0 (ler0n R 4) (real_power_nonnegative _ _))) (ler0n R 2)).
have coeff0 : 0 <= Gamma*dmax^+2/volume_A := divr_ge0 (mulr_ge0 Gamma0 (sqr_ge0 _)) (ltW va0).
split; first exact patch.1.
apply: le_trans patch.2 _.
exact: (lerD (ler_wpM2l coeff0 f_bound) (lexx _)).
Qed.

End InterpolationEndpointLtwoPatch.
