(** MK2, Lemma 6.14, pp. 19–21. Compare the nonlinear actions
    by linearising at the comparison differential. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts EuclideanRankOneInner FiniteCoordinates EllipticSymbolOperator
  EuclideanLebesgueDimensions EuclideanBallVolume InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormDifferentialUP Distributions SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureSubsetIntegral MeasureIntegralUP MeasureIntegralGraphEquivalence RestrictedIntegralIdentity
  SummableRealFunctionUP FiniteLpLowerLimitFiniteness ExtendedPositivePower RealPowerContinuity
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import VectorSobolevTrace NegativeNorms EllipticOperators Ellipticity EnergyTestGradient HessianRemainder EllipticActionMeasurability.
From MK2 Require Import ComparisonFromDirichlet ComparisonTraceEmbedding ComparisonGradientField
  ComparisonHessianRemainder ComparisonCoefficientActions ComparisonCovectorGrowth.
From Federer Require Import MeasurableFunctionUP PartialFunctionBasic.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NonlinearLoneComparison.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation W := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation b0 := (@mk2_6_5_laplacian_form R m k).
Local Notation op := (symmetric_operator_norm GH.1 NS).
Local Notation U a r := [set x : E | NX (x-a)<r].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation DD W hW := (@distribution_space R X Y NX NY GX GY W hW).
Local Notation Neg W hW := (@mk2_6_6_negative_norm R m k W hW 0 +oo).
Local Notation GradN U p F := (finite_total_scalar_lp_norm (mu U) p%:E (fun x : E => NH (F x))).
Local Notation GradL U p F := (total_scalar_lp (mu U) p%:E (fun x : E => NH (F x))).
Local Notation Trace W hW p u F := (@mk2_6_16_vector_w1p_zero_trace R m k W hW p u F).
Local Notation Sob W hW u F := (@mk2_6_2_vector_w1p R m k W hW 2 u F).
Local Notation act W hW := (@mk2_6_2_L_action R m k W hW W).

Local Lemma gradient_square_from_ltwo (V : set E) (D : X -> H) :
  measure_measurable Leb V -> GradL V 2 D ->
  is_elliptic_gradient_square V D ((GradN V 2 D)^+2).
Proof.
move=> hV hLp.
pose d x := NH (D x).
have hN := @function_seminorm_nonnegative R E (total_scalar_lp (mu V) 2%:E)
  (finite_total_scalar_lp_norm (mu V) 2%:E)
  (@finite_total_scalar_lp_norm_laws R E (mu V) (hm V) 2%:E) d hLp.
have hi := @nonnegative_total_lp_power_integral R E (mu V) (hm V) 2 d hLp
  (fun x => inner_norm_nonnegative hH _).
rewrite (real_power_two hN) in hi.
rewrite /is_elliptic_gradient_square.
apply: (@restricted_integral_zero_extension_iff R E Leb hLeb V _ _ hV).1.
apply: (measure_integral_graph_equivalent _ hi)=> x z.
rewrite real_total_integrand_graph /extended_positive_power.
change ((RealPower.real_power (NH (D x)) 2)%:E = z <-> ((NH (D x))^+2)%:E = z).
by rewrite (real_power_two (inner_norm_nonnegative hH (D x))).
Qed.

Theorem mk2_6_14_lone_nonlinear_comparison :
  exists (eps : R) (Gamma : R -> R), 0 < eps <= 1/2 /\
  (forall s t, s <= t -> Gamma s <= Gamma t) /\
  (forall L, 0 <= L -> 0 < Gamma L) /\
  forall (a : X) (r : R) (hU : forall x, U a r x -> norm_domain_interior NX (U a r) x)
    (dF : H -> Hom H R^o) (Hess : H -> A) (u v w : X -> Y) (Du Dv Dw : X -> H)
    Lambda Theta Lw,
    0 < r -> 0 <= Lambda -> 0 <= Theta -> 0 <= Lw -> r*Lw <= Theta ->
    (forall z, (op (Hess z-b0)%R <= eps%:E)%E) ->
    (forall z z', (op (Hess z-Hess z')%R <= (Lambda*NH (z-z'))%:E)%E) ->
    (forall t, exists L : H -> Hom H R^o,
      (forall z, has_norm_differential NH NS setT (fun q => dF q t) z (L z)) /\
      forall z s, L z s = elliptic_form_value (Hess z) s t) ->
    Sob (U a r) hU u Du -> Sob (U a r) hU v Dv ->
    Trace (U a r) hU 2 (fun x => v x-u x) (fun x => Dv x-Du x) ->
    (forall x, U a r x -> has_norm_differential NX NY (U a r) w x (Dw x)) ->
    (forall x y, U a r x -> U a r y -> NH (Dw x-Dw y) <= Lw*NX (x-y)) ->
    exists Lu Lv : DD (U a r) hU, act (U a r) hU dF Du Lu /\ act (U a r) hU dF Dv Lv /\
    (((r^+m.+1)^-1)%:E * (finite_total_scalar_lp_norm (mu (U a r)) 1%:E
      (fun x : E => NY (v x-u x)))%:E <=
     (Gamma (Lambda*Theta)*(r^+m)^-1)%:E *
     (Neg (U a r) hU (Lv-Lu) +
      (Lambda*((GradN (U a r) 2 (fun x => Du x-Dw x))^+2 +
                (GradN (U a r) 2 (fun x => Dv x-Dw x))^+2))%:E))%E.
Proof.
have [eps [Gamma [heps [hMono [hGamma hCompare]]]]] := @mk2_6_14_comparison_with_linearised_coefficients R n k.
exists eps, Gamma; split=> //; split=> //; split=> //.
move=> a r hU dF Hess u v w Du Dv Dw Lambda Theta Lw hr hLam hTheta hLw hTheta0
  hSmall hLip hD hu hv hTrace _ hLipW.
pose V := U a r.
have hVM : measure_measurable Leb V := @gt_ball_lebesgue_measurable R m a r.
have heps0 := ltW (andP heps).1.
have hHalf : (1 / 2 : R) < 1 by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n.
have hEps1 := le_lt_trans (andP heps).2 hHalf.
pose K := 1+eps.
have hK0 : 0 <= K := addr_ge0 ler01 heps0.
have hHess z := (@mk2_6_9_form_perturbation R m k (Hess z) eps heps0 hEps1 (hSmall z)).2.
have [avg [hBorel [hAvgM [hRemainder hSegment]]]] :=
  @mk2_6_14_borel_hessian_remainder R m k dF Hess K Lambda hK0 hLam hHess hLip hD.
pose mass := omega*r^+m.
have hOm0 : 0 <= omega := ltW (@euclidean_unit_ball_volumeE R m).2.
have hMass : 0 <= mass by rewrite /mass mulr_ge0 // exprn_ge0 // ltW.
have hVol : mu V setT=mass%:E.
  rewrite /measure_restrict setIT.
  have e : V=[set x : E | `|x-a|<r] by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE.
  rewrite e; exact: (@euclidean_ball_measure R m a r hr).
have hFinite : (mu V setT < +oo)%E by rewrite hVol ltry.

have hDiff z z' t : `|dF z t-dF z' t| <= K*NH (z-z')*NH t.
  rewrite (hSegment z' z t) mulrAC.
  exact: (@elliptic_form_value_bound R H NH GH (avg (z',z-z')) K (hAvgM (z',z-z')) t (z-z')).
have [[M [hM hGrowth]] hDFBorel] := @mk2_6_14_covector_growth_of_difference_bound R m k dF K hK0 hDiff.
have hLowerNorm F : GradL V 2 F -> GradL V 1 F.
  move=> hF.
  exact: (@mk2_6_14_nonnegative_lone_from_ltwo R E (mu V) (hm V) mass hMass hVol
    (fun x => NH (F x)) (fun x => inner_norm_nonnegative hH _) hF).1.
have construct_action (F : X -> H) :
  is_measure_measurable_function (mu V) (partial_function_total (F : E -> W)) ->
  GradL V 1 F -> exists A0 : DD V hU, act V hU dF F A0.
  move=> hFM hFL.
  have hVM0 : measure_measurable Leb (V `&` V) by rewrite setIid.
  have hFM0 : is_measure_measurable_function (mu (V `&` V)) (partial_function_total (F : E -> W)).
    by rewrite setIid.
  have hFL0 : GradL (V `&` V) 1 F by rewrite setIid.
  exact: (@mk2_6_2_measurable_L_exists_of_growth R m k V hU V dF F M
    hVM0 hM hGrowth (fun j => hDFBorel
      (euclidean_rank_one_hom (@coordinate_basis R m j.1) (@coordinate_basis R k j.2))) hFM0 hFL0).
have [Lu hLu] := construct_action Du hu.2.1 (hLowerNorm Du hu.2.2.2.1).
have [Lv hLv] := construct_action Dv hv.2.1 (hLowerNorm Dv hv.2.2.2.1).
exists Lu, Lv; split=> //; split=> //.

have [hW hWL] := @mk2_6_14_lipschitz_gradient_on_ball R m k a r Dw Lw hr hLw hFinite hLipW.
have hTrace1 := @mk2_6_14_zero_trace_ltwo_to_lone R m k V hU mass _ _ hMass hVol hTrace.
have hDL := hTrace1.1.2.2.2.1.
have hu2 := @mk2_6_16_hom_difference_l2 R m k V Du Dw hu.2.1 hW hu.2.2.2.1 hWL.
have hv2 := @mk2_6_16_hom_difference_l2 R m k V Dv Dw hv.2.1 hW hv.2.2.2.1 hWL.
have huSq := @gradient_square_from_ltwo V (fun x => Du x-Dw x) hVM hu2.
have hvSq := @gradient_square_from_ltwo V (fun x => Dv x-Dw x) hVM hv2.
pose B x := Hess (Dw x).
pose Q x := (avg (Du x,Dv x-Du x)-B x)%R.
have [TQ [TB [hTQ hTB]]] :=
  @mk2_6_14_averaged_and_frozen_actions R m k V hU avg Hess Du Dv Dw K Lambda
  hVM hLam hBorel hAvgM hHess hLip hu.2.1 hv.2.1 hW hDL.
have hPoint x t : V x -> dF (Dv x) t-dF (Du x) t =
    elliptic_form_value (Q x+B x) t (Dv x-Du x).
  move=> _; rewrite /Q subrK; exact: (hSegment (Du x) (Dv x) t).
have [_ hEq] := @mk2_6_14_distribution_linearisation R m k V hU hVM dF Du Dv Q B Lu Lv TQ TB
  hLu hLv hTQ hTB hPoint.
have hNear : measure_almost_everywhere (mu V) [set x | (op (B x-b0)%R <= eps%:E)%E].
  apply: (@measure_almost_everywhere_mono R E (mu V) (hm V) setT _ _ (measure_almost_everywhere_true (hm V))).
  by move=> x _; exact: (hSmall (Dw x)).
have hLipB x y : V x -> V y -> (op (B x-B y)%R <= ((Lambda*Lw)*NX (x-y))%:E)%E.
  move=> hx hy; apply: le_trans (hLip (Dw x) (Dw y)) _.
  rewrite lee_fin -mulrA; exact: (ler_wpM2l hLam (hLipW x y hx hy)).
have hLT : r*(Lambda*Lw) <= Lambda*Theta.
  have e : r*(Lambda*Lw) = Lambda*(r*Lw) by rewrite mulrCA.
  rewrite e; exact: (@ler_wpM2l R Lambda hLam _ _ hTheta0).
have hQP x : V x -> (op (Q x) <= (Lambda*(NH (Dv x-Dw x)+NH (Du x-Dw x))/2)%:E)%E.
  move=> _; exact: (hRemainder (Du x) (Dv x) (Dw x)).
exact: (@hCompare a r hU Q B u v Du Dv Dw (Lv-Lu) TQ TB Lambda Theta (Lambda*Lw) _ _
  hr hLam hTheta (mulr_ge0 hLam hLw) hLT hTrace hNear hLipB hQP huSq hvSq hTQ hTB hEq).
Qed.
End NonlinearLoneComparison.
