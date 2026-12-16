(** MK2, Lemma 6.16, pp. 21–22.
    The actual averaged Hessian is admissible in the weak identity,
    and the negative norm can be used at its exact finite value. *)
From mathcomp Require Import all_boot all_order all_algebra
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundedHessianComparison.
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

Theorem mk2_6_16_bounded_hessian_weak_comparison (u v w : X -> Y)
    (dF : H -> Hom H R^o) (Hess : H -> B) (Du Dv Dw : X -> H)
    (S : DD) (c M : R) :
  measure_measurable Leb (U : set T) -> 0 < c -> 0 <= M ->
  (forall z, (opnorm (Hess z) <= M%:E)%E) ->
  (forall z t, c*(NH t)^+2 <= elliptic_form_value (Hess z) t t) ->
  (forall t, exists L : H -> Hom H R^o,
    (forall z, has_norm_differential NH NS setT (fun q => dF q t) z (L z)) /\
    forall z s, L z s = elliptic_form_value (Hess z) s t) ->
  Sob u Du -> Sob v Dv -> Sob w Dw ->
  @mk2_6_16_vector_w1p_zero_trace R m k U hU 2
    (fun x => v x-u x) (fun x => Dv x-Du x) ->
  @mk2_6_2_L_action R m k U hU U dF Dv S ->
  @mk2_6_2_L_action R m k U hU U dF Dw 0 ->
  (Neg S \is a fin_num) /\
  (l2 (fun x => Dv x-Du x) <= c^-1 * (M * (l2 (fun x => Du x-Dw x)) + fine (Neg S)))%R.
Proof.
move=> hMu hc hM hHess hLower hD hu hv hw hTrace hvAct hwAct.
have [avg [hBorel [hAvgM [hAvgC hF]]]] :=
  @mk2_6_16_borel_averaged_hessian_family R m k dF Hess c M hM hHess hLower hD.
pose V x := Dv x-Dw x.
pose D x := Dv x-Du x.
pose E x := Du x-Dw x.
pose A x := avg (Dw x,V x).
have hMfield F G :
  is_measure_measurable_function mu (partial_function_total (fun x : T => (F x : W))) ->
  is_measure_measurable_function mu (partial_function_total (fun x : T => (G x : W))) ->
  is_measure_measurable_function mu (partial_function_total (fun x : T => (F x-G x : W))).
  exact: (@mk2_6_16_measurable_hom_subtract R m k T mu hm F G).
have hDMeas := hMfield _ _ hv.2.1 hu.2.1.
have hEMeas := hMfield _ _ hu.2.1 hw.2.1.
have hVMeas := hMfield _ _ hv.2.1 hw.2.1.
have hLpDiff F G :
  is_measure_measurable_function mu (partial_function_total (fun x : T => (F x : W))) ->
  is_measure_measurable_function mu (partial_function_total (fun x : T => (G x : W))) ->
  L2 F -> L2 G -> L2 (fun x => F x-G x).
  exact: (@mk2_6_16_hom_difference_l2 R m k U F G).
have hE := hLpDiff _ _ hu.2.1 hw.2.1 hu.2.2.2.1 hw.2.2.2.1.
have hV := hLpDiff _ _ hv.2.1 hw.2.1 hv.2.2.2.1 hw.2.2.2.1.
have hA x := hAvgM (Dw x,V x).
have hC : measure_almost_everywhere mu
    [set x : T | c*(NH (D x))^+2 <= elliptic_form_value (A x) (D x) (D x)].
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ (measure_almost_everywhere_true hm))=> x _.
  exact: (hAvgC (Dw x,V x) (D x)).
have hSegment : measure_almost_everywhere mu [set x : T |
    forall t, dF (Dv x) t-dF (Dw x) t = elliptic_form_value (A x) t (V x)].
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ (measure_almost_everywhere_true hm))=> x _ t.
  have e : Dw x+V x=Dv x by rewrite /V addrC subrK.
  have h := hF (Dw x,V x) t.
  change (dF (Dw x+V x) t-dF (Dw x) t = elliptic_form_value (A x) t (V x)) in h.
  by rewrite e in h.
have hTest theta := @mk2_6_16_smooth_test_gradient_l2 R m k U hU theta.
have hPair F G :=
  @mk2_6_16_measurable_averaged_hessian_pairing R m k T mu hm avg Dw V F G hBorel hw.2.1 hVMeas.
have hTwo : (1 <= p)%E by rewrite lee_fin ler1n.
have hN0 := @mk2_6_6_negative_norm_nonnegative R m k U hU 0 p S hTwo.
have hNSmall : (Neg S <= (M * l2 V)%:E)%E.
  refine ((@mk2_6_6_negative_norm_le R m k U hU 0 p S (M * l2 V)).2 _).
  move=> theta hTheta.
  have [t [ht hBound]] := @mk2_6_16_mixed_energy_l2_bound R T H _ hH mu A M hm hM hA
    (grad theta) V (hTest theta).2 hV (hPair _ _ (hTest theta).1 hVMeas).
  have h := @mk2_6_16_weak_identity R m k U hU dF A Dw Dv Dw S theta t 0 hMu hvAct hwAct hSegment ht _.
  have hz : is_measure_integral mu (real_total_integrand
    (fun x : T => elliptic_form_value (A x) (grad theta x) (Dw x-Dw x))) 0%E.
    have e : (fun x : T => elliptic_form_value (A x) (grad theta x) (Dw x-Dw x)) = (fun _ : T => 0).
      by apply: funext=> x; rewrite subrr (bil0r (elliptic_form_symmetric_bilinear (A x)).1).
    rewrite e.
    apply: (@measure_almost_zero_integral R T mu hm).
    apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ (measure_almost_everywhere_true hm))=> x _.
    by apply/real_total_integrand_graph.
  have hVal := h hz.
  rewrite oppr0 sub0r in hVal.
  have hNorm := @mk2_6_16_test_l2_norm R m k U hU theta (hTest theta).2.
  have hUnit : l2 (grad theta) <= 1 by move: hTheta; rewrite hNorm lee_fin.
  have hV0 := @function_seminorm_nonnegative _ _ _ _ (finite_total_scalar_lp_norm_laws hm p) _ hV.
  rewrite -normrN -hVal.
  apply: le_trans hBound _.
  have hMul := @ler_wpM2l R (M * l2 V) (mulr_ge0 hM hV0) (l2 (grad theta)) 1 hUnit.
  by rewrite mulrAC; rewrite mulr1 in hMul.
have hFin : Neg S \is a fin_num.
  rewrite ge0_fin_numE //; exact: le_lt_trans hNSmall (ltry _).
have hNum : Neg S = (fine (Neg S))%:E by rewrite fineK.
have hb : 0 <= fine (Neg S) := fine_ge0 hN0.
split=> //.
have hNeg : (Neg S <= (fine (Neg S))%:E)%E by rewrite -hNum.
exact: (@mk2_6_16_zero_trace_comparison R m k U hU A u v dF Du Dv Dw S c M (fine (Neg S))
  hMu hc hM hb hA hC hTrace hE (hPair _ _ hDMeas hDMeas)
  (fun theta => hPair _ _ (hTest theta).1 hDMeas)
  (fun theta => hPair _ _ (hTest theta).1 hEMeas) hvAct hwAct hSegment
  hNeg).
Qed.
End BoundedHessianComparison.
