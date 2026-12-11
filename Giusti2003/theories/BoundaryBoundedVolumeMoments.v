(** Giusti (2003), section 10.4, (10.61)–(10.63), pp. 368–369.
    A bounded volume load has a square moment bounded by the volume
    of the patch. This supplies both data bounds in (10.54) at the
    Campanato exponent equal to the spatial dimension. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerMetric InnerNorm EuclideanLebesgueDimensions MeasureUP MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralComparison MeasureIntegralUniqueness MeasurableFunctionUP
  PartialFunctionBasic PartialExtendedOrderLoci SummableRealFunctionUP
  FiniteMeasureBoundedNorm EllipticL2SquaredIntegral RadialHolderExtensionPolar
  RealPower RealPowerNaturalHausdorff RealPowerExponentOrder.
From Giusti2003 Require Import BoundaryHalfCube.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma giusti_10_63_bounded_volume_square_moment (R : realType) (E : choiceType)
    (Y : lmodType R) (dot : Y -> Y -> R) (hY : is_inner_product dot)
    (mu : set E -> \bar R) (hm : is_measure mu) (V M : R)
    (g : E -> inner_metric_space hY) :
  0 <= M -> mu setT=V%:E ->
  is_measure_measurable_function mu (partial_function_total g) ->
  measure_almost_everywhere mu [set x | inner_norm hY (g x) <= M] ->
  exists q, is_measure_integral mu
      (real_total_integrand (fun x => (inner_norm hY (g x))^+2)) q%:E /\
    0 <= q <= M^+2*V.
Proof.
move=> hM hV hg hBound.
pose f x := (inner_norm hY (g x))^+2.
have hF := (@elliptic_total_l2_squared_integral R E mu Y dot hY g hm hg).1.
have hC := @finite_measure_constant_integral R E mu hm V (M^+2) hV.
have hC0 : is_measure_integral mu (real_total_integrand (fun _ => M^+2)) (M^+2*V)%:E.
  by apply: (measure_integral_graph_equivalent _ hC)=> x z; rewrite real_total_integrand_graph.
have hLe : measure_almost_everywhere mu
    (partial_extended_le_locus (real_total_integrand f) (real_total_integrand (fun _ => M^+2))).
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hBound)=> x hx.
  exists (f x)%:E,(M^+2)%:E; split; first by rewrite real_total_integrand_graph.
  split; first by rewrite real_total_integrand_graph.
  by rewrite lee_fin /f (ler_sqr (inner_norm_nonnegative hY (g x)) hM).
have hRight : exists b, is_measure_integral mu (real_total_integrand (fun _ => M^+2)) b /\ (b < +oo)%E.
  by exists (M^+2*V)%:E; split=> //; rewrite ltry.
have [a [b [ha [hb hAB]]]] := @measurable_integral_comparison R E mu hm _ _ hF hC0.1 hLe (or_introl hRight).
have eB := measure_integral_unique hb hC0.
rewrite eB in hAB.
have ha0 := @total_integral_nonnegative R E mu f a hm (fun x => sqr_ge0 _) ha.
case: a ha hAB ha0=> [q| |] ha hAB ha0.
- by exists q; split=> //; move: hAB ha0; rewrite !lee_fin=> -> ->.
- by rewrite leye_eq in hAB.
by rewrite leeNy_eq in ha0.
Qed.

Theorem giusti_10_63_half_cube_bounded_volume_moments (R : realType) (n k : nat) :
  let m := n.+1 in
  let E := inner_metric_space (@euclidean_inner_productP R m) in
  let hY := @euclidean_inner_productP R k in
  let Leb := @euclidean_lebesgue_measure R m in
  let Q := @giusti_10_7_half_cube R n in
  forall (g : E -> inner_metric_space hY) M s beta,
    0 <= M -> 0 < s -> s <= 1 -> 0 < beta -> beta <= m%:R ->
    is_measure_measurable_function (measure_restrict Leb (Q s)) (partial_function_total g) ->
    measure_almost_everywhere (measure_restrict Leb (Q s)) [set x | inner_norm hY (g x) <= M] ->
    exists q, is_measure_integral (measure_restrict Leb (Q s))
        (real_total_integrand (fun x => (inner_norm hY (g x))^+2)) q%:E /\
      (0 <= q <= (2:R)^+n*M^+2*real_power s m%:R) /\ q <= (2:R)^+n*M^+2*real_power s beta.
Proof.
move=> m E hY Leb Q g M s beta hM hs hs1 hBeta hBetaM hg hAE.
pose V := s*(2*s)^+n.
pose mu := measure_restrict Leb (Q s).
have hm := @measure_restrict_is_measure R E Leb (@euclidean_lebesgue_is_measure R m) (Q s).
have eV : mu setT = V%:E.
  by rewrite /mu /measure_restrict setIT; exact: (@giusti_10_7_half_cube_volume R n s hs).2.
have [q [hq /andP[hq0 hqV]]] := @giusti_10_63_bounded_volume_square_moment
  R E (R_n R k) (@euclidean_inner_product R k) hY mu hm V M g hM eV hg hAE.
have e0 : M^+2*V = (2:R)^+n*M^+2*real_power s m%:R.
  rewrite (@real_power_natural_exponent R s m (ltW hs)) /V /m [s^+n.+1]exprS (exprMn n (2:R) s).
  ring.
rewrite e0 in hqV.
exists q; split; first exact hq.
split; first by rewrite hq0 hqV.
apply: le_trans hqV _.
apply: (@ler_wpM2l R _ (mulr_ge0 (exprn_ge0 _ (ler0n R 2)) (sqr_ge0 M))).
exact: (@real_power_exponent_order_below_one R s beta m%:R (ltW hs) hs1 hBeta hBetaM).
Qed.
