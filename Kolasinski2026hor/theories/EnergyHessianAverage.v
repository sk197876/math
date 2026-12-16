(** MK2, Lemma 6.16, pp. 21–22. The averaged Hessian retains
    the upper operator bound and the lower quadratic bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanHomInnerCharts
  InnerNorm HilbertFormCompactness RealNormUP RealMetricBackground NormClassOneUP
  SymmetricForms SymmetricOperatorNormUP SymmetricOperatorNorm EllipticSystemForms
  LebesgueScalarMeasure MeasureUP MeasureSubsetIntegral MeasureIntegralUP
  MeasureIntegralComparison MeasureIntegralUniqueness RealSubsetIntegralGraph
  SummableRealFunctionUP SummableRealArithmetic TotalScalarCutoff
  ScalarBetaMoment ScalarBetaCoefficient ScalarUnitMixedPower
  VectorDaniellPairingMeasurability RealTotalCharacteristicBounds.
From MK2 Require Import HessianRemainder EnergyComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EnergyHessianAverage.
Variables (R : realType) (m k : nat).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hH).
Local Notation hN := (inner_norm_real_norm hH).
Local Notation NR := (fun z : R^o => `|z|).
Local Notation B := (S_m H R^o 2).
Local Notation opnorm := (@symmetric_operator_norm R H R^o N hN.1 NR 2).
Local Notation T := (real_line_metric R).
Local Notation I := ([set t : T | (t : R) \in `[0,1]]).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation hm := (@lebesgue_scalar_is_measure R).
Local Notation integral f a :=
  (is_measure_subset_integral mu I (real_total_integrand f) (a%:E)).

Local Lemma integral_segment_constant (a : R) :
  integral (fun _ : T => a) a.
Proof.
have h := @scalar_beta_moment R 0 0.
have e : @scalar_unit_mixed_power R 0 0 = (fun _ : T => 1).
  by apply: funext=> t; rewrite /scalar_unit_mixed_power !expr0 mulr1.
rewrite e /scalar_beta_coefficient /= fact0 mulr1 divr1 in h.
have hc := (@real_subset_integral_total R T mu I _ _ _
  (@total_scalar_cutoff_on R T I (fun _ => 1)) (@total_scalar_cutoff_off R T I (fun _ => 1))).1 h.
have hScale := @real_total_integral_scale R T mu hm _ _ a hc.
rewrite mulr1 in hScale.
apply: (@real_subset_integral_total R T mu I _ _ _ _ _).2 hScale.
- move=> t ht; by rewrite total_scalar_cutoff_on // mulr1.
- move=> t ht; by rewrite total_scalar_cutoff_off // mulr0.
Qed.

(** The integral of each matrix entry is the corresponding
    evaluation of the same symmetric form. *)
Theorem mk2_6_16_average_hessian_bounds (K : R -> B) (A : B) (c M : R) :
  (forall z, (opnorm (K z) <= M%:E)%E) ->
  (forall z v, c * (N v)^+2 <= elliptic_form_value (K z) v v) ->
  (forall s : 2.-tuple H, integral (fun z : T => K z s) (A s)) ->
  (opnorm A <= M%:E)%E /\
  forall v, c * (N v)^+2 <= elliptic_form_value A v v.
Proof.
move=> hM hc hA.
have hCut f a : integral f a ->
    is_measure_integral mu (real_total_integrand (total_scalar_cutoff I f)) a%:E.
  exact: (@real_subset_integral_total R T mu I f (total_scalar_cutoff I f) a%:E
    (@total_scalar_cutoff_on R T I f) (@total_scalar_cutoff_off R T I f)).1.
split.
  apply/symmetric_operator_norm_bound=> s hs.
  have hi := hCut _ _ (hA s).
  have hC := hCut _ _ (integral_segment_constant M).
  have hBound t : `|total_scalar_cutoff I (fun z : T => K z s) t| <=
      total_scalar_cutoff I (fun _ : T => M) t.
    case: (pselect (I t))=> ht; last by rewrite !total_scalar_cutoff_off // normr0.
    rewrite !total_scalar_cutoff_on // -lee_fin.
    exact: le_trans (symmetric_operator_norm_upper hN.1 NR (K t) hs) (hM t).
  have [d [hd hB]] := real_total_dominated_integral hm hi.1 hC hBound.
  rewrite (EFin_inj (measure_integral_unique hi hd)).
  exact: hB.
move=> v.
have hInt := hCut _ _ (hA [tuple v; v]).
have hC := hCut _ _ (integral_segment_constant (c * (N v)^+2)).
rewrite -lee_fin; apply: (measure_integral_monotone hm hC hInt).
apply: (@real_total_pointwise_order_almost R T mu hm _ _)=> t.
case: (pselect (I t))=> ht; last by rewrite !total_scalar_cutoff_off.
by rewrite !total_scalar_cutoff_on //; exact: hc.
Qed.

(** The averaged form in the printed comparison identity, with
    explicit continuity of the slot functions on the segment. *)
Theorem mk2_6_16_average_hessian (dF : H -> Hom H R^o) (Hess : H -> B)
    (s t : H) (c M : R) :
  (forall w, exists L : H -> Hom H R^o,
    is_norm_class_one_field N NR setT (fun z => dF z w) L /\
    forall z v, L z v = elliptic_form_value (Hess z) v w) ->
  (forall v w, norm_class_zero NR NR setT
    (fun r => elliptic_form_value (Hess (s+r*:(t-s))) v w)) ->
  (forall z, (opnorm (Hess z) <= M%:E)%E) ->
  (forall z v, c * (N v)^+2 <= elliptic_form_value (Hess z) v v) ->
  exists A : B, (opnorm A <= M%:E)%E /\
    (forall v, c * (N v)^+2 <= elliptic_form_value A v v) /\
    forall w, dF t w - dF s w = elliptic_form_value A w (t-s).
Proof.
move=> hDiff hCont hM hc.
pose K r := Hess (s+r*:(t-s)).
have [A hA] := @mk2_6_14_average_hessian_form R m k K hCont.
have [hNorm hQuad] := @mk2_6_16_average_hessian_bounds K A c M
  (fun r => hM _) (fun r v => hc _ v) hA.
exists A; split=> //; split=> // w.
have [L [hL hEq]] := hDiff w.
have hSeg := @mk2_6_16_segment_linearisation R m k dF Hess s t w L hL hEq.
have hAvg := hA [tuple (t-s); w].
have h := EFin_inj (measure_integral_unique hSeg hAvg).
by rewrite h (elliptic_form_symmetric_bilinear A).2.
Qed.
End EnergyHessianAverage.
