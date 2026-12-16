(** MK2, Lemma 6.16, pp. 21–22. Test the linearised equation
    with a sequence approaching the zero-trace comparison gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  NormDifferentialUP CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureRestriction Distributions
  MeasureUP MeasureAlmostUP MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From MK2 Require Import EnergyComparison EnergyL2Passage NegativeNorms.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EnergyWeakComparison.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).

Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation value := (@distribution_value R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (tv theta)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation p := ((2:R)%:E).
Local Notation length F := (fun x : T => NH (F x)).
Local Notation L2 F := (total_scalar_lp mu p (length F)).
Local Notation l2 F := (finite_total_scalar_lp_norm mu p (length F)).

Variable A : X -> S_m H R^o 2.
Local Notation energy F G := (real_total_integrand
  (fun x : T => elliptic_form_value (A x) (F x) (G x))).
Local Notation integrable F G := (is_measure_measurable_function mu (energy F G)).
Local Notation integral F G a := (is_measure_integral mu (energy F G) (a%:E)).

(** [D] and [E] represent D(v-u) and D(u-w). This is the passage
    from the tested identity in 6.16 to its conclusion, using
    explicit approximating gradients and the averaged Hessian. *)
Theorem mk2_6_16_comparison_by_approximation (D E : X -> H)
    (S : DD) (theta : nat -> DT) (c M b : R) :
  0 < c -> 0 <= M -> 0 <= b ->
  (forall x, (@symmetric_operator_norm R H R^o NH GH.1
    (fun z : R^o => (`|z|)%R) 2 (A x) <= M%:E)%E) ->
  measure_almost_everywhere mu
    [set x | c * (NH (D x))^+2 <= elliptic_form_value (A x) (D x) (D x)] ->
  L2 D -> L2 E -> (forall n, L2 (grad (theta n))) ->
  (forall n, L2 (fun x => grad (theta n) x - D x)) ->
  integrable D D -> (forall n, integrable (grad (theta n)) D) ->
  (forall n, integrable (grad (theta n)) E) ->
  (forall n a e, integral (grad (theta n)) D a -> integral (grad (theta n)) E e ->
    a = - e - value S (theta n)) ->
  (@mk2_6_6_negative_norm R m k U hU 0 p S <= b%:E)%E ->
  (forall eps : R, 0 < eps -> exists j, forall n, (j <= n)%N ->
    l2 (fun x => grad (theta n) x - D x) < eps) ->
  l2 D <= c^-1 * (M * l2 E + b).
Proof.
move=> hc hM hb hA hLower hD hE hTheta hDiff hEnergy hMixD hMixE hEq hNeg hApprox.
have hm := measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) (U : set T).
pose G n := grad (theta n).
have hMixed := @mk2_6_16_mixed_energy_l2_bound R T H Q hH mu A M hm hM hA.
have [v [hv _]] := hMixed D D hD hD hEnergy.
have [a ha] := choice (fun n => hMixed (G n) D (hTheta n) hD (hMixD n)).
have [e he] := choice (fun n => hMixed (G n) E (hTheta n) hE (hMixE n)).
have hCoercive := @mk2_6_16_coercive_energy_integral R T H Q hH mu hm A D c v hD hLower hv.
have hNonneg F : L2 F -> 0 <= l2 F.
  exact: (function_seminorm_nonnegative (@finite_total_scalar_lp_norm_laws R T mu hm p)).
have hAct n : `|value S (theta n)| <= b * l2 (G n).
  have hq : (1 <= p)%E by rewrite lee_fin ler1n.
  exact: (@mk2_6_16_distribution_test_bound R m k U hU p S (theta n) b
    (l2 (G n)) hq (hNonneg _ (hTheta n))
    (@mk2_6_16_test_l2_norm R m k U hU (theta n) (hTheta n)) hNeg).
have hLimitEnergy := @mk2_6_16_mixed_energy_limit R T H Q hH mu A M hm hM hA
  G D D a v hDiff hD (fun n => (ha n).1) hv hApprox.
have hLimitNorm := @mk2_6_16_gradient_norm_limit R T H Q hH mu hm G D
  hD hTheta hDiff hApprox.
apply: (@mk2_6_16_comparison_from_test_limits R c M (l2 D) (l2 E) b v a e
  (fun n => value S (theta n)) (fun n => l2 (G n))
  hc hM (hNonneg _ hD) (hNonneg _ hE) hb hCoercive _ _ hAct hLimitEnergy hLimitNorm).
- move=> n; exact: hEq n _ _ (ha n).1 (he n).1.
- move=> n.
  have eNorm : M * l2 E * l2 (G n) = M * l2 (G n) * l2 E by ring.
  by rewrite eNorm; exact: (he n).2.
Qed.
End EnergyWeakComparison.
