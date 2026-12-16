(** MK2, Lemma 6.16, pp. 21–22.
    The actual averaged forms can be chosen simultaneously over
    the two segment parameters, with Borel scalar evaluations. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanHomInnerCharts
  InnerNorm HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP SymmetricForms SymmetricOperatorNorm EllipticSystemForms
  MeasureIntegralUniqueness MetricProductBackground RealMetricBackground BorelFunctionUP
  InnerMetric NormMetricScaleContinuity BorelFunctionBasic.
From MK2 Require Import EnergyHessianBounded EnergyHessianAverageBorelSlot.
From Federer Require Import MeasureSubsetIntegral LebesgueScalarMeasure SummableRealFunctionUP.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AverageFamily.
Variables (R : realType) (m k : nat).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation N := (inner_norm (@euclidean_hom_inner_productP R m k)).
Local Notation hN := (inner_norm_real_norm (@euclidean_hom_inner_productP R m k)).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation B := (S_m H R^o 2).
Local Notation opnorm := (@symmetric_operator_norm R H R^o N hN.1 NS 2).
Local Notation T := (real_line_metric R).
Local Notation E := (real_norm_metric_space hN).
Local Notation PN := (metric_product E E).
Local Notation W := (inner_metric_space (@euclidean_hom_inner_productP R m k)).
Local Notation P := (metric_product W W).

Theorem mk2_6_16_borel_averaged_hessian_family_with_integrals (dF : H -> Hom H R^o) (Hess : H -> B) (c M : R) :
  0 <= M ->
  (forall z, (opnorm (Hess z) <= M%:E)%E) ->
  (forall z v, c*(N v)^+2 <= elliptic_form_value (Hess z) v v) ->
  (forall w, exists L : H -> Hom H R^o,
    (forall z, has_norm_differential N NS setT (fun q => dF q w) z (L z)) /\
    forall z v, L z v = elliptic_form_value (Hess z) v w) ->
  exists A : P -> B, (forall u w, is_borel_function (fun p : P => (elliptic_form_value (A p) u w : T))) /\
  (forall p, (opnorm (A p) <= M%:E)%E) /\
  (forall p v, c*(N v)^+2 <= elliptic_form_value (A p) v v) /\
  (forall p w, dF (p.1+p.2) w-dF p.1 w = elliptic_form_value (A p) w p.2) /\
  forall p u w, is_measure_subset_integral (@lebesgue_scalar_measure R) `[0,1]
    (real_total_integrand (fun r => elliptic_form_value (Hess (p.1+r*:p.2)) u w))
    (elliptic_form_value (A p) u w)%:E.
Proof.
move=> hM0 hM hc hD.
have hExists (p : P) := @mk2_6_16_bounded_hessian_average_integrals R m k
  dF Hess p.1 (p.1+p.2) c M hM0 hM hc hD.
have [A hA] := choice hExists.
exists A; split.
- move=> u w.
  have [L [hL hEqL]] := hD w.
  have [b [hB hb]] := @mk2_6_16_hessian_average_slot_borel R m k
    dF Hess M hM0 hM u w L hL hEqL.
  pose j (p : P) := ((p.1 : E),(p.2 : E)) : PN.
  have hj : continuous j.
    apply: (@metric_fixed_lipschitz_continuous R P PN j 1 ler01)=> p q.
    rewrite mul1r !metric_product_distanceE.
    exact: lexx _.
  have eSub (p : P) : p.1+p.2-p.1=p.2 by rewrite [p.1+p.2]addrC addrK.
  have e : (fun p : P => (elliptic_form_value (A p) u w : T)) = b \o j.
    apply: funext=> p.
    have hi := (hA p).2.2.2 u w.
    rewrite eSub in hi.
    exact: EFin_inj (measure_integral_unique hi (hb (j p))).
  rewrite e; exact: borel_function_composition (continuous_borel_function hj) hB.
split; first by move=> p; exact: (hA p).1.
split; first by move=> p; exact: (hA p).2.1.
have eSub (p : P) : p.1+p.2-p.1=p.2 by rewrite [p.1+p.2]addrC addrK.
split.
- move=> p w; have hi := (hA p).2.2.1 w.
  by rewrite eSub in hi.
move=> p u w; have hi := (hA p).2.2.2 u w.
by rewrite eSub in hi.
Qed.

Theorem mk2_6_16_borel_averaged_hessian_family (dF : H -> Hom H R^o) (Hess : H -> B) (c M : R) :
  0 <= M ->
  (forall z, (opnorm (Hess z) <= M%:E)%E) ->
  (forall z v, c*(N v)^+2 <= elliptic_form_value (Hess z) v v) ->
  (forall w, exists L : H -> Hom H R^o,
    (forall z, has_norm_differential N NS setT (fun q => dF q w) z (L z)) /\
    forall z v, L z v = elliptic_form_value (Hess z) v w) ->
  exists A : P -> B, (forall u w, is_borel_function (fun p : P => (elliptic_form_value (A p) u w : T))) /\
  (forall p, (opnorm (A p) <= M%:E)%E) /\
  (forall p v, c*(N v)^+2 <= elliptic_form_value (A p) v v) /\
  forall p w, dF (p.1+p.2) w-dF p.1 w = elliptic_form_value (A p) w p.2.
Proof.
move=> hM0 hM hc hD.
have [A [hA [hAM [hAC [hF _]]]]] :=
  @mk2_6_16_borel_averaged_hessian_family_with_integrals dF Hess c M hM0 hM hc hD.
by exists A.
Qed.
End AverageFamily.
