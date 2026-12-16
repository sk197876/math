(** MK2, Remark 6.9(c), pp. 17–18. First variation of the nonlinear energy. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormedCurveDerivativeUP DominatedParametricPartial
  MeasureUP MeasureAlmostUP MeasureAlmostBasic PartialDominatedConvergence
  PartialAbsolutePartsGraph PartialExtendedOrderLoci MeasureBoundedConvergence
  MeasureIntegralUP MeasureIntegralUniqueness SummableRealFunctionUP
  SummableRealArithmetic ExtendedRealOrderLimit RealErrorOrderLimit
  GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm InnerMetric HilbertFormCompactness EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext NormBoundedLinearTopology NormMetric
  Distributions CurrentMapDifferential MeasureRestriction MeasureSubsetIntegral
  RestrictedIntegralIdentity RealCurveDerivativeUP.
From MK2 Require Import EllipticOperators.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NonlinearEnergyVariation.
Variables (R : realType) (X : choiceType) (V : lmodType R).
Variable mu : set X -> \bar R.
Hypothesis hmu : is_measure mu.
Variable N : V -> R.
Hypothesis hN : is_real_norm N.
Variables (F : V -> R^o) (dF : V -> Hom V R^o).
Variables (u v : X -> V).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Integral G b := (is_measure_integral mu (real_total_integrand G) b%:E).

(** Source for [mk2_6_9_nonlinear_energy_variation]: Remark 6.9(c),
    pp. 17–18. The Lipschitz bound supplies an integrable majorant for
    the quotient, so the derivative of the integral is the integral
    of the pointwise derivative. The assumed finite integrals specify
    the energy and the pairing with the variation. *)
Theorem mk2_6_9_nonlinear_energy_variation (J : R -> R^o) (b C : R) :
  0 <= C ->
  (forall z w, `|F z - F w| <= C * N (z - w)) ->
  (forall z, has_norm_differential N NS setT F z (dF z)) ->
  is_measure_summable mu (real_total_integrand (fun x => N (v x))) ->
  (forall t, Integral (fun x => F (u x + t *: v x)) (J t)) ->
  Integral (fun x => dF (u x) (v x)) b ->
  punctured_norm_limit NS (fun t => t^-1 *: (J t - J 0)) b.
Proof.
move=> hC hLip hD [a hA] hJ hB.
pose P t x := F (u x + t *: v x).
pose Q (t : R) x := t^-1 * (P t x - F (u x)).
pose B x := dF (u x) (v x).
pose H x := C * N (v x).
have hH : is_measure_summable mu (real_total_integrand H).
  exists (C * a); exact: (real_total_integral_scale hmu C hA).
have hZero : Integral (fun x => F (u x)) (J 0).
  have e : (fun x => F (u x + 0 *: v x)) = (fun x => F (u x)).
    by apply: funext=> x; rewrite scale0r addr0.
  by move: (hJ 0); rewrite e.
have hQ t : Integral (Q t) (t^-1 * (J t - J 0)).
  exact: (real_total_integral_scale hmu t^-1
    (real_total_integral_subtract hmu (hJ t) hZero)).
have hBounds t x : t != 0 -> `|Q t x| <= H x.
  move=> ht; rewrite /Q normrM normfV.
  have hL := hLip (u x + t *: v x) (u x).
  rewrite addrAC subrr add0r (real_seminorm_scale hN.1) in hL.
  have hInv : 0 <= `|t|^-1 by rewrite invr_ge0 normr_ge0.
  apply: le_trans (ler_wpM2l hInv hL) _.
  rewrite /H (mulrCA C `|t| (N (v x)))
    (mulrA (`|t|^-1) `|t| (C * N (v x))) mulVf ?mul1r //.
  by rewrite normr_eq0.
move=> eps heps; apply: contrapT=> hNot.
have hSeq k : exists t : R, (0 < `|t| < k.+1%:R^-1) /\
    eps <= `|t^-1 * (J t - J 0) - b|.
  apply: contrapT=> hNone; apply: hNot.
  exists (k.+1%:R^-1); split; first by rewrite invr_gt0 ltr0n.
  move=> t ht; rewrite ltNge; apply/negP=> hBad; apply: hNone.
  by exists t.
have [t ht] := choice hSeq.
have hSmall k : `|t k| < k.+1%:R^-1 := (andP (ht k).1).2.
have hNonzero k : t k != 0.
  by move: (andP (ht k).1).1; rewrite normr_gt0.
have hDom k : measure_almost_everywhere mu (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand (Q (t k))))
    (real_total_integrand H)).
  apply: (measure_almost_everywhere_mono hmu _ (measure_almost_everywhere_true hmu))=> x _.
  exists (`|Q (t k) x|)%:E, (H x)%:E; split.
    exists (Q (t k) x)%:E; split; first exact/real_total_integrand_graph.
    by rewrite abse_EFin.
  split; first exact/real_total_integrand_graph.
  by rewrite lee_fin; exact: hBounds (hNonzero k).
have hConv : measure_almost_everywhere mu (partial_extended_convergence_locus
    (fun k => real_total_integrand (Q (t k))) (real_total_integrand B)).
  apply: (measure_almost_everywhere_mono hmu _ (measure_almost_everywhere_true hmu))=> x _.
  exists (fun k => (Q (t k) x)%:E), (B x)%:E; split.
    by move=> k; exact/real_total_integrand_graph.
  split; first exact/real_total_integrand_graph.
  apply: real_error_extended_order_limit=> c hc.
  have [d [hd hDiff]] := norm_differential_directional_limit hN GS
    (hD (u x)) (v x) hc.
  have [M hM] := shrinking_sequence_bound hSmall hd.
  exists M=> k hk; apply: hDiff.
  by rewrite (andP (ht k).1).1 hM.
have [r [e [z [hr [hz [_ [_ hLim]]]]]]] := measure_bounded_convergence hmu
  hH (fun k => (hQ (t k)).1) hB.1 hDom hConv.
have hzEq : z = b := EFin_inj (measure_integral_unique hz hB).
have hrEq k : r k = (t k)^-1 * (J (t k) - J 0).
  exact: EFin_inj (measure_integral_unique (hr k) (hQ (t k))).
have hUpper : (b%:E < (b+eps)%:E)%E by rewrite lte_fin ltrDl.
have hLower : ((b-eps)%:E < b%:E)%E by rewrite lte_fin ltrBlDl ltrDr.
rewrite hzEq in hLim.
have [k1 hk1] := hLim.1 _ hLower.
have [k2 hk2] := hLim.2 _ hUpper.
pose k := maxn k1 k2.
have h1 := hk1 k (leq_maxl k1 k2).
have h2 := hk2 k (leq_maxr k1 k2).
move: h1 h2; rewrite !lte_fin=> h1 h2.
have hNear : `|r k - b| < eps.
  rewrite ltr_norml; apply/andP; split; lra.
by move: hNear; rewrite hrEq ltNge (ht k).2.
Qed.
End NonlinearEnergyVariation.

Section NonlinearEulerLagrange.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation val := (@distribution_value R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (tv theta)).
Local Notation mu := (measure_restrict Leb (U : set T)).

(** Source for [mk2_6_9_nonlinear_euler_lagrange]: Remark 6.9(c),
    pp. 17–18. The negative of the first variation against a compact
    test equals the action of the distribution in Definition 6.2(a). *)
Corollary mk2_6_9_nonlinear_euler_lagrange (F : H -> R^o)
    (dF : H -> Hom H R^o) (Du : X -> H) (C : R) (S : DD)
    (theta : DT) (J : R -> R^o) :
  @open NT U -> 0 <= C ->
  (forall z w, `|F z - F w| <= C * NH (z - w)) ->
  (forall z, has_norm_differential NH (fun z : R^o => `|z|) setT F z (dF z)) ->
  is_measure_summable mu (real_total_integrand (fun x => NH (grad theta x))) ->
  (forall t, is_measure_subset_integral Leb (U : set T)
    (real_total_integrand (fun x => F (Du x + t *: grad theta x))) (J t)%:E) ->
  @mk2_6_2_L_action R m k U hU U dF Du S ->
  has_real_curve_derivative J 0 (- val S theta).
Proof.
move=> hOpen hC hL hD hGrad hJ hAction.
have hM := euclidean_distribution_measure_open hOpen.
have hConvert G a : is_measure_subset_integral Leb (U : set T)
    (real_total_integrand G) a%:E ->
    is_measure_integral mu (real_total_integrand G) a%:E.
  exact: (@restricted_integral_zero_extension_iff R T Leb hLeb U
    (real_total_integrand G) a%:E hM).2.
have hI t := @hConvert _ _ (hJ t).
have hS := hAction theta.
rewrite setIid in hS.
have hB := @hConvert _ _ hS.
have hLimit := @mk2_6_9_nonlinear_energy_variation R T H mu
  (measure_restrict_is_measure hLeb U) NH GH F dF Du (grad theta)
  J (- val S theta) C hC hL hD hGrad hI hB.
move=> e he; have [d [hd hBnd]] := @hLimit e he.
exists d; split=> // t ht.
by rewrite add0r /GRing.scale /= mulrC; exact: hBnd.
Qed.
End NonlinearEulerLagrange.
