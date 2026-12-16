(** Menne (2013), Lemma 3.6, p. 725. The averaged Hessian
    turns the increment of the first differential into the
    bilinear form used in the translated weak equation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom RealNormUP NormMetric MetricProductBackground
  NormDifferentialUP ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne
  MultilinearSuccessorArguments NormHigherDifferentialUP SegmentAverageCalculus
  InnerProductUP Bilinear SymmetricForms SymmetricOperatorNorm EllipticSystemForms
  RealMetricBackground LebesgueScalarMeasure LebesgueCharacteristicQuotients
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness
  MeasureSubsetIntegral RestrictedIntegralIdentity MeasureIntegralGraphEquivalence SummableRealFunctionUP.
From Menne2013 Require Import HessianSegmentIntegral.
From Menne2013 Require Import HessianSegmentCoefficientFamily.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HessianSegmentCoefficientAction.
Variables (R : realType) (H : lmodType R).
Variable N : H -> R.
Hypothesis hN : is_real_norm N.
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hNS := (scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o N NS hN hNS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o N NS hN hNS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o N NS hN hNS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j H R^o N NS hN hNS).
Variables (G : H -> R^o) (D : forall j, H -> Z j).
Hypothesis hD : forall j x, has_norm_higher_differential N ev ZN setT G j x (D j x).
Local Notation DG z := (continuous_multilinear_one_operator (hZ 1%N) (D 1%N z)).
Local Notation A := (S_m H R^o 2).
Local Notation op := (@symmetric_operator_norm R H R^o N hN.1 NS 2).
Local Notation T := (real_line_metric R).
Local Notation E := (real_norm_metric_space hN).
Local Notation P := (metric_product E E).
Local Notation I := ([set t : T | (t : R) \in `[0,1]]).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Local Notation mu := (measure_restrict Leb I).
Local Notation hm := (measure_restrict_is_measure hL I).
Local Notation V := (@elliptic_form_value R H).
Variable Hess : H -> A.
Hypothesis hEval : forall z t, Hess z t=ev 2%N [ffun j => tnth t j] (D 2%N z).

Theorem menne_3_6_actual_average_coefficient_action (A0 : A) (L M delta : R) :
  0 <= L -> 0 <= M ->
  (forall z, ZN 2%N (D 2%N z) <= M) ->
  (forall z, (op (Hess z) <= M%:E)%E) ->
  (forall z, (op (Hess z-A0)%R <= delta%:E)%E) ->
  (forall z y, (op (Hess z-Hess y)%R <= (L*N (z-y))%:E)%E) ->
  exists B : P -> A,
    (forall u w, continuous (fun p : P => (V (B p) u w : T))) /\
    (forall p, (op (B p) <= M%:E)%E) /\
    (forall p, (op (B p-A0)%R <= delta%:E)%E) /\
    forall (z v w : E) h, DG (z+h*:v) w-DG z w=h*V (B (z,h*:v)) v w.
Proof.
move=> hL0 hM0 hD2 hH2 hClose hLip.
have [B [hCont [hBound [hDist hInt]]]] :=
  @menne_3_6_continuous_average_coefficient R H N hN Hess A0 L M delta hL0 hH2 hClose hLip.
exists B; split; first exact hCont.
split; first exact hBound.
split; first exact hDist.
move=> z v w h.
pose q := h*:v.
have e t : ev 2%N (multilinear_successor_arguments [ffun _ : 'I_1 => w] q) (D 2%N (z+t*:q)) =
    V (Hess (z+t*:q)) q w.
  rewrite (elliptic_form_symmetric_bilinear (Hess (z+t*:q))).2 /elliptic_form_value hEval -segment_successor_pair.
  congr (ev 2%N (multilinear_successor_arguments _ q) (D 2%N (z+t*:q))).
  by apply/ffunP=> i; rewrite !ffunE (ord1 i).
have hAct := @menne_3_6_segment_hessian_action R H N hN G D hD M z q w hM0 hD2.
have hMeas := @lebesgue_closed_test_interval_measurable R 0 1.
have hRestr := (@restricted_integral_zero_extension_iff R T Leb hL I _ _ hMeas).2 hAct.
have hPart := @measure_integral_graph_equivalent R T mu _ (real_total_integrand (fun t => V (Hess (z+t*:q)) q w)) _ _ hRestr.
have hEq := hPart ltac:(by move=> t b; rewrite !real_total_integrand_graph e).
have hResult := measure_integral_unique hEq (hInt (z,q) q w).
rewrite (EFin_inj hResult).
by rewrite /q (bilZl (elliptic_form_symmetric_bilinear (B (z,h*:v))).1).
Qed.
End HessianSegmentCoefficientAction.
