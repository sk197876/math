(** MK2, Lemma 7.6. Apply Lemma 6.16 with the modified
    integrand's ellipticity constants, and use that both
    Euler–Lagrange distributions vanish. *)
From mathcomp Require Import all_boot all_order all_algebra lra ring
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormDifferentialUP
  CurrentMapDifferential EuclideanLebesgueDimensions MeasureRestriction Distributions
  MeasureUP MeasurableFunctionUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralUniqueness MeasureConullZeroIntegral
  PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP
  SummableRealArithmetic SymmetricForms SymmetricOperatorNorm EllipticSystemForms Bilinear
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From MK2 Require Import EllipticOperators NegativeNorms VectorSobolevTrace
  EnergyL2Passage EnergyWeakIdentity EnergyZeroTraceComparison.
From MK2 Require Import EnergyHessianAverageFamily EnergyHessianMeasuredFields EnergyTestGradient.
Import Order.TTheory GRing.Theory Num.Theory.
From MK2 Require Import EnergyBoundedHessianComparison.
From Federer Require Import TotalScalarLpNormLaws FunctionLatticeSeminormUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletComparisonFactor.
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
Local Notation W := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation B := (S_m H R^o 2).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation opnorm := (@symmetric_operator_norm R H R^o NH GH.1 NS 2).

Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation value := (@distribution_value R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (tv theta)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set T)).
Local Notation p := ((2:R)%:E).
Local Notation length F := (fun x : T => NH (F x)).
Local Notation L2 F := (total_scalar_lp mu p (length F)).
Local Notation l2 F := (finite_total_scalar_lp_norm mu p (length F)).
Local Notation Sob := (@mk2_6_2_vector_w1p R m k U hU 2).
Local Notation Neg := (@mk2_6_6_negative_norm R m k U hU 0 p).

Local Notation Act := (@mk2_6_2_L_action R m k U hU U).

Theorem mk2_7_6_dirichlet_comparison_factor_three
    (g u w : X -> Y) (dF : H -> Hom H R^o) (Hess : H -> B) (Dg Du Dw : X -> H) epsilon :
  measure_measurable Leb (U : set T) -> 0 <= epsilon <= 1/2 ->
  (forall z, (opnorm (Hess z) <= (1+epsilon)%:E)%E) ->
  (forall z t, (1-epsilon)*(NH t)^+2 <= elliptic_form_value (Hess z) t t) ->
  (forall t, exists L : H -> Hom H R^o,
    (forall z, has_norm_differential NH NS setT (fun q => dF q t) z (L z)) /\
    forall z s, L z s = elliptic_form_value (Hess z) s t) ->
  Sob g Dg -> Sob u Du -> Sob w Dw ->
  @mk2_6_16_vector_w1p_zero_trace R m k U hU 2
    (fun x => u x-g x) (fun x => Du x-Dg x) ->
  Act dF Du 0 -> Act dF Dw 0 ->
  (l2 (fun x => Du x-Dg x) <= (3 * l2 (fun x => Dg x-Dw x))%R)%R.
Proof.
move=> hMu /andP [he0 heHalf] hUpper hLower hD hg hu hw hTrace hActu hActw.
have hc : 0 < 1-epsilon by lra.
have hM : 0 <= 1+epsilon := addr_ge0 ler01 he0.
have [_ hComp] :=
  @mk2_6_16_bounded_hessian_weak_comparison R m k U hU g u w dF Hess Dg Du Dw
    0 (1-epsilon) (1+epsilon) hMu hc hM hUpper hLower hD hg hu hw hTrace hActu hActw.
have h0 : (Neg (0:DD) <= (0:R)%:E)%E.
  apply: (@mk2_6_6_negative_norm_le R m k U hU 0 p (0:DD) 0).2=> theta _.
  have e : value (0:DD) theta=0.
    change (hom_as_linear (hom_as_linear value 0) theta = 0).
    by rewrite linear0 hom_as_linearE hom_zeroE.
  by rewrite e normr0.
have hN0 : (0 <= Neg (0:DD))%E.
  apply: (@mk2_6_6_negative_norm_nonnegative R m k U hU 0 p (0:DD)).
  by change (is_true ((1:R)%:E <= (2:R)%:E)%E); rewrite lee_fin ler1n.
have eN : Neg (0:DD) = (0:R)%:E by apply/eqP; rewrite eq_le h0 hN0.
rewrite eN /= addr0 in hComp.
apply: le_trans hComp _.
have hL := @mk2_6_16_hom_difference_l2 R m k U Dg Dw hg.2.1 hw.2.1 hg.2.2.2.1 hw.2.2.2.1.
have h0L : 0 <= l2 (fun x => Dg x-Dw x).
  exact: (function_seminorm_nonnegative (@finite_total_scalar_lp_norm_laws R T mu hm p) hL).
have hRatio : (1-epsilon)^-1*(1+epsilon) <= 3.
  rewrite mulrC ler_pdivrMr //.
  lra.
pose A := l2 (fun x => Dg x-Dw x).
have e : (1-epsilon)^-1*((1+epsilon)*A) = ((1-epsilon)^-1*(1+epsilon))*A by ring.
rewrite -/A e.
exact: (@ler_wpM2r R A h0L _ _ hRatio).
Qed.
End DirichletComparisonFactor.
