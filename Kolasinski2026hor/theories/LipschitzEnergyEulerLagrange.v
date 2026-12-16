(** MK2, Remark 6.9(c), pp. 17–18. Construct the Euler–Lagrange
    action and the finite signed energy curve for a Lipschitz
    class-one integrand, and differentiate the curve at zero. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner FiniteCoordinates InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample
  NormDifferentialUP NormClassOneUP NormDifferentialLipschitzBound RealCurveDerivativeUP
  Distributions CurrentMapDifferential
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral RestrictedIntegralIdentity
  MeasurableFunctionUP PartialFunctionBasic BorelFunctionBasic RealMetricBackground
  SummableRealFunctionUP TotalScalarLpUP TotalScalarPairing.
From GT2001 Require Import SobolevLonePassage.
From MK2 Require Import EllipticOperators EllipticActionMeasurability
  NonlinearEnergyVariation EnergyTestGradient.
From MK2 Require Import LipschitzEnergyIntegral.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EulerLagrange.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation N := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation W := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hMu := (measure_restrict_is_measure hm (U : set T)).
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation dv := (@distribution_value R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (tv theta)).
Local Notation M f := (is_measure_measurable_function mu (partial_function_total (f : X -> W))).
Local Notation Int f a := (is_measure_subset_integral Leb (U : set T) (real_total_integrand f) a%:E).
Variables (F : H -> R^o) (dF : H -> Hom H R^o) (Du : X -> H).
Local Notation L1 f := (total_scalar_lp mu 1%:E (fun x : X => N (f x))).

Theorem mk2_6_9_lipschitz_energy_euler_lagrange (mass C : R) :
  @open XT U -> mu setT=mass%:E -> 0 <= C ->
  (forall z w, `|F z-F w| <= C*N (z-w)) ->
  is_norm_class_one_field N NS setT F dF -> M Du -> L1 Du ->
  exists S : DD, @mk2_6_2_L_action R m k U hU U dF Du S /\
    forall theta : DT, exists J : R -> R^o,
      (forall t, Int (fun x => F (Du x+t*:grad theta x)) (J t)) /\
      has_real_curve_derivative J 0 (-dv S theta).
Proof.
move=> hOpen hMass hC hLip hF hu hLu.
have hUM := @euclidean_distribution_measure_open R m U hOpen.
have hM0 : 0 <= mass.
  by move: (@measure_nonnegative R T mu hMu setT); rewrite hMass lee_fin.
have hDf z := norm_class_one_differential hF (a:=z) Logic.I.
have hGrowth z w : `|dF z w| <= C*(1+N z)*N w.
  have hD := @norm_differential_global_lipschitz_bound R H R^o N NS GH GS F z (dF z) C
    (hDf z) hLip w.
  have hFactor : N w <= (1+N z)*N w.
    have h1 : (1:R) <= 1+N z by rewrite lerDl inner_norm_nonnegative.
    have h := ler_wpM2r (inner_norm_nonnegative hH w) h1.
    by rewrite mul1r in h.
  have hScale := ler_wpM2l hC hFactor.
  have e : C*((1+N z)*N w) = C*(1+N z)*N w by ring.
  rewrite e in hScale.
  exact: (le_trans hD hScale).
have hDMeas : measure_measurable Leb ((U : set T) `&` U) by rewrite setIid.
have hEntry ij := @continuous_borel_function W (real_line_metric R) _
  (@mk2_6_2_differential_entries_continuous R m k F dF hF ij).
have hMeas' : is_measure_measurable_function (measure_restrict Leb (U `&` U))
    (partial_function_total (Du : T -> W)) by rewrite setIid.
have hLp' : total_scalar_lp (measure_restrict Leb (U `&` U)) 1%:E (fun x : T => N (Du x)).
  by rewrite setIid.
have [S hS] := @mk2_6_2_measurable_L_exists_of_growth R m k U hU U dF Du C
  hDMeas hC hGrowth hEntry hMeas' hLp'.
exists S; split=> // theta.
have [hV hLv] := @mk2_6_16_smooth_test_gradient_l2 R m k U hU theta.
have hTwo : 1 < (2:R) by rewrite ltr1n.
have hL := @gt_7_5_finite_mass_lone R T mu hMu 2 hTwo mass
  (fun x => N (grad theta x)) hM0 hMass hLv.
have hAu := @total_scalar_lone_absolute_integral R T mu hMu (fun x => N (Du x)) hLu.
have hAv := @total_scalar_lone_absolute_integral R T mu hMu (fun x => N (grad theta x)) hL.
rewrite [fun x => `|N (Du x)|](_ : _ = fun x => N (Du x)) in hAu;
  last by apply: funext=> x; rewrite ger0_norm ?inner_norm_nonnegative.
rewrite [fun x => `|N (grad theta x)|](_ : _ = fun x => N (grad theta x)) in hAv;
  last by apply: funext=> x; rewrite ger0_norm ?inner_norm_nonnegative.
have hEach t := @mk2_6_9_lipschitz_energy_integral R m k T mu hMu F Du (grad theta)
  mass C _ _ hMass hC hLip hu hV hAu hAv t.
have [J hJ] := choice hEach.
have hSigned t : Int (fun x => F (Du x+t*:grad theta x)) (J t).
  exact: (@restricted_integral_zero_extension_iff R T Leb hm U _ _ hUM).1 (hJ t).
exists J; split=> //.
apply: (@mk2_6_9_nonlinear_euler_lagrange R m k U hU F dF Du C S theta J
  hOpen hC hLip hDf _ hSigned hS).
by eexists; exact: hAv.
Qed.
End EulerLagrange.
