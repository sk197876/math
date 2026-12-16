(** MK2, Remark 6.9(c), pp. 17–18. For a finite-measure domain,
    the Lipschitz bound yields finite signed energy integrals along
    the line of gradient variations. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanHomInnerCharts
  InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness RealNormUP NormMetric
  LocalUniquenessExample NormMetricScaleContinuity MetricProductBackground
  MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence MeasurableFunctionUP MeasurableTotalBasic
  BorelFunctionBasic PartialFunctionBasic TotalScalarLpUP TotalScalarPairing
  ScalarCountableEmbedding FiniteMeasureBoundedNorm
  SummableRealFunctionUP SummableRealArithmetic VectorDaniellPairingMeasurability.
From MK2 Require Import EnergyHessianMeasuredFields.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EnergyIntegral.
Variables (R : realType) (m k : nat).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hH).
Local Notation W := (inner_metric_space hH).
Local Notation P := (metric_product W W).
Local Notation S := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable F : H -> R.
Variables u v : X -> W.
Local Notation M f := (is_measure_measurable_function mu (partial_function_total f)).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation val t := (fun x => F (u x+t*:v x)).

Theorem mk2_6_9_lipschitz_energy_integral (mass C a b : R) :
  mu setT=mass%:E -> 0 <= C ->
  (forall z w, `|F z-F w| <= C*N (z-w)) ->
  M u -> M v -> Int (fun x => N (u x)) a -> Int (fun x => N (v x)) b ->
  forall t, exists j, Int (val t) j.
Proof.
move=> hMass hC hLip hu hv ha hb t.
pose phi (z : P) := (F (z.1+t*:z.2) : S).
have hL : 0 <= C*(1+`|t|) by rewrite mulr_ge0 // addr_ge0 ?normr_ge0 ?ler01.
have hPhi : continuous phi.
  apply: (@metric_fixed_lipschitz_continuous R P S phi _ hL)=> x y.
  rewrite metric_product_distanceE.
  change (`|phi x-phi y| <= C*(1+`|t|)*Num.max (N (x.1-y.1)) (N (x.2-y.2))).
  apply: le_trans (hLip _ _) _.
  have e : (x.1+t*:x.2)-(y.1+t*:y.2) = (x.1-y.1)+t*:(x.2-y.2).
    by rewrite scalerBr opprD addrACA.
  have hStep : N ((x.1+t*:x.2)-(y.1+t*:y.2)) <=
      (1+`|t|)*Num.max (N (x.1-y.1)) (N (x.2-y.2)).
    rewrite e.
    apply: le_trans (inner_norm_triangle hH _ _) _.
    rewrite inner_normZ mulrDl mul1r.
    apply: lerD; first by rewrite le_max lexx.
    have hMax : N (x.2-y.2) <= Num.max (N (x.1-y.1)) (N (x.2-y.2)).
      by rewrite le_max lexx orbT.
    exact: (ler_wpM2l (normr_ge0 t) hMax).
  have hB := ler_wpM2l hC hStep.
  have eB : C*((1+`|t|)*Num.max (N (x.1-y.1)) (N (x.2-y.2))) =
      C*(1+`|t|)*Num.max (N (x.1-y.1)) (N (x.2-y.2)) by ring.
  by rewrite eB in hB.
have hPair := @mk2_6_16_measurable_hom_pair R m k X mu hm u v hu hv.
have hV := @measurable_total_borel_postcomposition R X P S mu hm _ phi hPair
  (continuous_borel_function hPhi).
have hVM : is_measure_measurable_function mu (real_total_integrand (val t)).
  exact: (@scalar_real_integrand_measurable R X mu hm (val t) hV).
have h0 : Int (fun _ => `|F 0|) (`|F 0|*mass).
  have h := @finite_measure_constant_integral R X mu hm mass `|F 0| hMass.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  by rewrite real_total_integrand_graph.
pose H0 x := `|F 0|+C*N (u x)+(C*`|t|)*N (v x).
have hI : Int H0 (`|F 0|*mass+C*a+(C*`|t|)*b).
  have hU := @real_total_integral_scale R X mu hm (fun x => N (u x)) a C ha.
  have hV' := @real_total_integral_scale R X mu hm (fun x => N (v x)) b (C*`|t|) hb.
  have hSum := @real_total_integral_add R X mu hm _ _ _ _ h0 hU.
  exact (@real_total_integral_add R X mu hm _ _ _ _ hSum hV').
have hDom x : `|val t x| <= H0 x.
  pose z := u x+t*:v x.
  have h := hLip z 0; rewrite subr0 in h.
  have hE : F z = (F z-F 0)+F 0 by rewrite subrK.
  have hSum := le_trans (ler_normD (F z-F 0) (F 0)) (lerD h (lexx _)).
  rewrite -hE in hSum.
  apply: le_trans hSum _.
  rewrite addrC /H0 -addrA lerD2l.
  have e : C*N (u x)+(C*`|t|)*N (v x) = C*(N (u x)+`|t|*N (v x)) by ring.
  rewrite e.
  have hN := inner_norm_triangle hH (u x) (t*:v x).
  rewrite inner_normZ in hN.
  exact: (ler_wpM2l hC hN).
have [j [hj _]] := @real_total_dominated_integral R X mu hm (val t) H0 _ hVM hI hDom.
by exists j.
Qed.
End EnergyIntegral.
