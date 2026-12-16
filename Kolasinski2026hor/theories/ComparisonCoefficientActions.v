(** MK2, Lemma 6.14, p. 20. Construct the signed distributions
    of the frozen Hessian and the averaged Hessian remainder. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts EuclideanRankOneInner FiniteCoordinates
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP Distributions SmoothCompactSet
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticEnergyComparison EllipticSymbolOperator SphereIntegralParametric
  BorelFunctionUP RealMetricBackground MetricProductBackground NormMetricScaleContinuity
  MeasureUP MeasureRestriction MeasurableFunctionUP PartialFunctionBasic MeasurableTotalBasic
  TotalScalarLpUP TotalScalarMeasurability ScalarRemainderMeasurability.
From MK2 Require Import EnergyHessianMeasuredFields EllipticOperators EllipticVariableAction.
From Federer Require Import BorelFunctionBasic WhitneyFormBridge.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonCoefficientActions.
Variables (R : realType) (m k : nat).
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
Local Notation E := (inner_metric_space hX).
Local Notation W := (inner_metric_space hH).
Local Notation P := (metric_product W W).
Local Notation T := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation op := (symmetric_operator_norm GH.1 (fun t : R^o => `|t|)).
Variable U : set E.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation act := (@mk2_6_2_T_action R m k U hU U).
Local Notation M f := (is_measure_measurable_function mu (total_scalar_function f)).
Local Notation Field f := (is_measure_measurable_function mu (partial_function_total f)).

Local Lemma action_from_slots (B : X -> A) (D : E -> W) K :
  measure_measurable Leb U -> Field D -> total_scalar_lp mu 1%:E (fun x => NH (D x)) ->
  (forall s t, M (fun x => elliptic_form_value (B x) s t)) ->
  (forall x, U x -> (op (B x) <= K%:E)%E) ->
  exists S : DD, act B D S.
Proof.
move=> hUM hD hLp hCoeff hK.
pose e (i : 'I_m * 'I_k) :=
  @euclidean_rank_one_hom R m k (@coordinate_basis R m i.1) (@coordinate_basis R k i.2).
have hN i : NH (e i) = 1.
  by rewrite /e rank_one_norm !coordinate_basis_inner_norm mulr1.
have hUM0 : measure_measurable Leb (U `&` U) by rewrite setIid.
have hD0 : is_measure_measurable_function (measure_restrict Leb (U `&` U)) (partial_function_total D).
  by rewrite setIid.
have hLp0 : total_scalar_lp (measure_restrict Leb (U `&` U)) 1%:E (fun x => NH (D x)).
  by rewrite setIid.
have hCoeff0 i j : is_measure_measurable_function (measure_restrict Leb (U `&` U))
  (total_scalar_function (fun x => elliptic_form_value (B x) (e i) (e j))).
  rewrite setIid; exact: hCoeff.
have hBound (C : smooth_compact_set GX U) :
    exists K0, forall x i j, smooth_compact_carrier C x -> `|elliptic_form_value (B x) (e i) (e j)| <= K0.
  exists K=> x i j hx.
  have hxU := smooth_compact_in_domain C x hx.
  have h := @elliptic_form_value_bound R H NH GH (B x) K (hK x hxU) (e i) (e j).
  by move: h; rewrite !hN !mulr1.
exact: (@mk2_6_2_T_exists_of_locally_bounded_coefficients R m k U hU U B D hUM0 hD0 hLp0 hCoeff0 hBound).
Qed.

Theorem mk2_6_14_averaged_and_frozen_actions (avg : P -> A) (Hess : H -> A)
    (Du Dv Dw : E -> W) K Lambda :
  measure_measurable Leb U -> 0 <= Lambda ->
  (forall s t, is_borel_function (fun p : P => (elliptic_form_value (avg p) s t : T))) ->
  (forall p, (op (avg p) <= K%:E)%E) ->
  (forall w, (op (Hess w) <= K%:E)%E) ->
  (forall w w', (op (Hess w-Hess w')%R <= (Lambda*NH (w-w'))%:E)%E) ->
  Field Du -> Field Dv -> Field Dw ->
  total_scalar_lp mu 1%:E (fun x => NH (Dv x-Du x)) ->
  exists TQ TB : DD,
    act (fun x => avg (Du x,Dv x-Du x)-Hess (Dw x)) (fun x => Dv x-Du x) TQ /\
    act (fun x => Hess (Dw x)) (fun x => Dv x-Du x) TB.
Proof.
move=> hUM hLam hAvg hAvgK hHessK hLip hu hv hw hL.
pose D x := (Dv x-Du x : W).
pose p x := ((Du x,D x) : P).
pose B x := Hess (Dw x).
pose Q x := (avg (p x)-B x)%R.
have hD : Field D := @mk2_6_16_measurable_hom_subtract R m k E mu hm Dv Du hv hu.
have hPair : Field p := @mk2_6_16_measurable_hom_pair R m k E mu hm Du D hu hD.
have hAv s t : Field (fun x => (elliptic_form_value (avg (p x)) s t : T)).
  exact: (@measurable_total_borel_postcomposition R E P T mu hm p _ hPair (hAvg s t)).
have hHess s t : is_borel_function (fun w : W => (elliptic_form_value (Hess w) s t : T)).
  apply: continuous_borel_function.
  have h0 : 0 <= Lambda*NH s*NH t.
    by rewrite !mulr_ge0 ?inner_norm_nonnegative.
  apply: (@metric_fixed_lipschitz_continuous R W T _ _ h0)=> w z.
  change (`|elliptic_form_value (Hess w) s t-elliptic_form_value (Hess z) s t| <=
    Lambda*NH s*NH t*NH (w-z)).
  rewrite -elliptic_form_value_sub.
  have h := @elliptic_form_value_bound R H NH GH (Hess w-Hess z)%R
    (Lambda*NH (w-z)) (hLip w z) s t.
  have e : Lambda*NH (w-z)*NH s*NH t = Lambda*NH s*NH t*NH (w-z) by ring.
  by rewrite e in h.
have hB s t : Field (fun x => (elliptic_form_value (B x) s t : T)).
  exact: (@measurable_total_borel_postcomposition R E W T mu hm Dw _ hw (hHess s t)).
have hB0 s t : M (fun x => elliptic_form_value (B x) s t).
  exact: (@real_total_scalar_measurable R E mu hm _ (hB s t)).
have hQ s t : M (fun x => elliptic_form_value (Q x) s t).
  apply: (@real_total_scalar_measurable R E mu hm).
  have e : (fun x : E => (elliptic_form_value (Q x) s t : T)) =
    fun x : E => (elliptic_form_value (avg (p x)) s t-elliptic_form_value (B x) s t : T).
    by apply: funext=> x; rewrite /Q elliptic_form_value_sub.
  rewrite e; exact: (@measurable_total_real_subtract R E mu hm _ _ (hAv s t) (hB s t)).
have hQK x : U x -> (op (Q x) <= (K+K)%:E)%E.
  move=> _; apply: symmetric_operator_norm_least=> t ht.
  have hA := le_trans (symmetric_operator_norm_upper GH.1 (fun z : R^o => `|z|) (avg (p x)) ht) (hAvgK (p x)).
  have hB1 := le_trans (symmetric_operator_norm_upper GH.1 (fun z : R^o => `|z|) (B x) ht) (hHessK (Dw x)).
  rewrite lee_fin in hA hB1.
  rewrite /Q sform_subE lee_fin.
  apply: le_trans (ler_normD _ _) _.
  by rewrite normrN; exact: lerD hA hB1.
have [TQ hTQ] := @action_from_slots Q D (K+K) hUM hD hL hQ hQK.
have [TB hTB] := @action_from_slots B D K hUM hD hL hB0 (fun x _ => hHessK (Dw x)).
by exists TQ, TB.
Qed.
End ComparisonCoefficientActions.
