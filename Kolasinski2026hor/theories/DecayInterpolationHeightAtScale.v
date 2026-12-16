(** Kolasiński, Lemma 9.22, equation (ks-poincare). Combine
    the two actual ball interpolation estimates, the matching
    triangle, and the good-base estimate from the tilt integral. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume
  EuclideanHomInnerCharts FiniteCoordinates Hom InnerMetric InnerNorm CoveringFamilyUP MetricClosedBalls HilbertFormCompactness
  RealNormUP NormMetric NormDifferentialUP MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureSubsetIntegral
  SummableRealFunctionUP TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP RealPower.
From MK2 Require Import DecayInterpolationMenne DecayMatchingExtensionInterpolation DecayComparisonDifferenceInterpolation
  DecayMatchingNormTriangle DecayMatchingGradientTransfer DecayMatchingGradientScale DecayInterpolationCombine.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayInterpolationHeightAtScale.
Variables (R : realType) (j l Q : nat).
Local Notation m := (j.+1).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation NX := (inner_norm (IP m)).
Local Notation NY := (inner_norm (IP l)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation mR := (m%:R:R).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation q := (Q%:R:R).
Local Notation root := (Num.sqrt q).
Local Notation Delta := (@mk2_9_22_interpolation_constant R m).
Variables (s lambda : R) (E A : set (X m)).
Local Notation U := (@metric_open_ball R (X m) 0 s).
Local Notation C := (@metric_closed_ball R (X m) 0 s).
Local Notation F := (E `&` U).
Local Notation mu := (measure_restrict Leb U).
Local Notation nu := (measure_restrict Leb E).
Local Notation L mu p := (total_scalar_lp mu (p:R)%:E).
Local Notation N mu p := (finite_total_scalar_lp_norm mu (p:R)%:E).
Local Notation scale := (real_power s (-((mR+2)/2))).
Local Notation gradient_scale := (real_power s (-(mR/2))).
Local Notation height_scale := (real_power s (-mR-1)).
Local Notation first := (real_power lambda mR^-1).
Local Notation lower := (real_power lambda (-(1/2))).
Variables (k K e1 e2 : X m -> R) (DK : X m -> Hom (R_n R m) R^o).
Variables (u : X m -> X l) (Du : X m -> Hom (R_n R m) (R_n R l)).
Local Notation d := (fun x : X m => NY (u x)).
Local Notation Dlength := (fun x : X m => inner_norm (@euclidean_hom_inner_productP R m l) (Du x)).
Local Notation Klength := (fun x : X m => NX ([ffun i : 'I_m => DK x (@coordinate_basis R m i)] : X m)).
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.

Theorem mk2_9_22_interpolation_height_at_scale (mass BK Bu Cu integral holes psi energy : R) :
  (2 <= m)%N -> (0 < Q)%N -> 0 < s -> 0 < lambda -> lambda <= omega/2 ->
  measure_measurable Leb U -> measure_measurable Leb E -> measure_measurable Leb A ->
  E `<=` C -> A `<=` U -> (Leb (U `\` A) <= (lambda*s^+m)%:E)%E ->
  0 < mass -> mu setT=mass%:E ->
  0 <= BK -> (forall x, `|K x| <= BK) -> (forall x y, `|K x-K y| <= 2*NX (x-y)) ->
  L nu 2 k -> (forall x, 0 <= k x) -> (forall x, E x -> k x <= `|K x|+root*d x) ->
  L mu 1 e1 -> L mu 1 e2 -> (forall x, 0 <= e2 x) -> (forall x, A x -> K x=root*e2 x) ->
  measure_almost_everywhere mu [set x : X m | has_norm_differential NX (fun v : R^o => `|v|) setT K x (DK x)] ->
  0 <= Bu -> 0 <= Cu -> (forall x, NY (u x) <= Bu) ->
  (forall x y, U x -> U y -> NY (u x-u y) <= Cu*NX (x-y)) ->
  measure_almost_everywhere mu [set x : X m | has_norm_differential NX NY U u x (Du x)] ->
  L mu 2 Dlength -> N mu 1 d <= N mu 1 e1+N mu 1 e2 -> N mu 2 Dlength <= 4*energy ->
  0 <= integral -> 0 <= holes -> 0 <= psi -> 0 <= energy -> Leb (U `\` F)=holes%:E ->
  is_measure_subset_integral Leb F (real_total_integrand (fun x => (Klength x)^+2)) integral%:E ->
  integral <= 2*q*s^+m*psi^+2 ->
  scale*N nu 2 k <= 4*q*Delta*(first*(gradient_scale*Num.sqrt holes+psi+gradient_scale*energy)+
    lower*(height_scale*N mu 1 e1+height_scale*N mu 1 e2)).
Proof.
move=> dim Q0 s0 lambda0 lambda_cap measured_U measured_E measured_A EC AU omitted mass0 volume
  BK0 bounded_K lips_K Lk k0 matching Le1 Le2 e20 coincide actual_K Bu0 Cu0 bounded_u lips_u actual_u
  LDu compare_mean compare_energy int0 holes0 psi0 energy0 holes_value I_good tilt_bound.
have [w [LK [LG [weak approx_K]]]] := @mk2_9_22_matching_extension_interpolation R m Q 0 s lambda A K e2 DK hU
  mass BK dim s0 lambda0 lambda_cap measured_U measured_A AU omitted mass0 volume BK0 bounded_K lips_K e20 coincide Le2 actual_K.
have [difference_lp [_ approx_u]] := @mk2_9_22_comparison_difference_interpolation R m l 0 s lambda u Du hU
  mass Bu Cu dim s0 lambda0 lambda_cap measured_U mass0 volume Bu0 Cu0 bounded_u lips_u actual_u LDu.
pose weak_length x := NX ([ffun i : 'I_m => w i x] : X m).
have weak_actual : measure_almost_everywhere mu [set x | weak_length x=Klength x /\ weak_length x <= 2].
  apply: (measure_almost_everywhere_mono (measure_restrict_is_measure LM U) _ weak)=> x [equal bound].
  split; last exact bound.
  change (weak_length x = Klength x).
  by rewrite /weak_length equal.
have FU : F `<=` U by move=> x [].
have measured_F := measure_measurable_intersection LM measured_E measured_U.
have [Ig bound_bad] := @mk2_9_22_matching_gradient_transfer R (X m) Leb U F weak_length Klength integral
  LM measured_F FU weak_actual I_good.
have grad_bound := @mk2_9_22_normalised_matching_gradient R (X m) Leb m Q U F weak_length s integral holes psi
  s0 int0 holes0 psi0 LM measured_U measured_F FU holes_value LG (fun _ => inner_norm_nonnegative (IP m) _) Ig bound_bad tilt_bound.
have triangle := @mk2_9_22_matching_ltwo_triangle R j s E k K d root
  s0 EC measured_E (sqrtr_ge0 _) Lk LK difference_lp k0 (fun _ => inner_norm_nonnegative (IP l) _) matching.
have gradient0 := real_power_nonnegative s (-(mR/2)).
have scale0 := real_power_nonnegative s (-((mR+2)/2)).
have hscale0 := real_power_nonnegative s (-mR-1).
have scaled_triangle : scale*N nu 2 k <= scale*N mu 2 K+root*(scale*N mu 2 d).
  have h := ler_wpM2l scale0 triangle.
  by rewrite mulrDr [scale*(root*N mu 2 d)]mulrCA in h.
have grad_u : gradient_scale*N mu 2 Dlength <= 4*(gradient_scale*energy).
  by have h := ler_wpM2l gradient0 compare_energy; rewrite [gradient_scale*(4*energy)]mulrCA in h.
have mean_u := ler_wpM2l hscale0 compare_mean.
rewrite mulrDr in mean_u.
have u_bound := le_trans approx_u (ler_wpM2l (@mk2_9_22_interpolation_constant_nonnegative R m)
  (lerD (lexx _) (ler_wpM2l (real_power_nonnegative _ _) mean_u))).
have seminorm0 := finite_total_scalar_lp_norm_laws (measure_restrict_is_measure LM U) (1:R)%:E.
have error1 := mulr_ge0 hscale0 (function_seminorm_nonnegative seminorm0 Le1).
have error2 := mulr_ge0 hscale0 (function_seminorm_nonnegative seminorm0 Le2).
have q1 : 1 <= q by rewrite ler1n.
rewrite [lower*(root*_)]mulrA in approx_K.
have combined := @mk2_9_22_combine_interpolation_bounds R q Delta first lower
  (scale*N nu 2 k) (scale*N mu 2 K) (scale*N mu 2 d)
  (gradient_scale*N mu 2 weak_length) (gradient_scale*N mu 2 Dlength)
  (gradient_scale*Num.sqrt holes) psi (gradient_scale*energy) (height_scale*N mu 1 e1) (height_scale*N mu 1 e2)
  q1 (@mk2_9_22_interpolation_constant_nonnegative R m) (real_power_nonnegative _ _) (real_power_nonnegative _ _)
  (mulr_ge0 gradient0 (sqrtr_ge0 _)) psi0 (mulr_ge0 gradient0 energy0) error1 error2
  scaled_triangle approx_K u_bound grad_bound grad_u.
exact: combined.
Qed.

End DecayInterpolationHeightAtScale.
