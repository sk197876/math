(** MK2, Lemma 6.16, pp. 21–22.
    The bounded actual second differential is enough to construct the
    averaged Hessian and recover the difference of first differentials. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanHomInnerCharts
  InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP SymmetricForms
  SymmetricOperatorNorm EllipticSystemForms MeasureIntegralUniqueness
  RealMetricBackground LebesgueScalarMeasure MeasureSubsetIntegral SummableRealFunctionUP.
From MK2 Require Import EnergyHessianAverage.
From MK2 Require Import EnergyHessianIntegrable EnergyHessianSegment EnergyHessianSlotIntegral.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundedHessianAverage.
Variables (R : realType) (m k : nat).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation N := (inner_norm (@euclidean_hom_inner_productP R m k)).
Local Notation hN := (inner_norm_real_norm (@euclidean_hom_inner_productP R m k)).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation B := (S_m H R^o 2).
Local Notation opnorm := (@symmetric_operator_norm R H R^o N hN.1 NS 2).

Theorem mk2_6_16_bounded_hessian_average_integrals (dF : H -> Hom H R^o) (Hess : H -> B)
    (s t : H) (c M : R) :
  0 <= M ->
  (forall z, (opnorm (Hess z) <= M%:E)%E) ->
  (forall z v, c*(N v)^+2 <= elliptic_form_value (Hess z) v v) ->
  (forall w, exists L : H -> Hom H R^o,
    (forall z, has_norm_differential N NS setT (fun q => dF q w) z (L z)) /\
    forall z v, L z v = elliptic_form_value (Hess z) v w) ->
  exists A : B, (opnorm A <= M%:E)%E /\
    (forall v, c*(N v)^+2 <= elliptic_form_value A v v) /\
    (forall w, dF t w-dF s w = elliptic_form_value A w (t-s)) /\
  forall u w, is_measure_subset_integral (@lebesgue_scalar_measure R) `[0,1]
    (real_total_integrand (fun r => elliptic_form_value (Hess (s+r*:(t-s))) u w))
    (elliptic_form_value A u w)%:E.
Proof.
move=> hM0 hM hc hD.
pose K r := Hess (s+r*:(t-s)).
have hSlot (u w : H) :
    exists a : R, is_measure_subset_integral (@lebesgue_scalar_measure R)
      [set r : real_line_metric R | (r : R) \in `[0,1]]
      (real_total_integrand (fun r : real_line_metric R => elliptic_form_value (K r) u w)) a%:E.
  have [L [hL hEq]] := hD w.
  exact: (@mk2_6_16_hessian_slot_on_line R m k dF Hess s (t-s) u w L M hM0 hM hL hEq).
have [A hA] := @mk2_6_16_integrable_average_hessian_form R m k K hSlot.
have [hNorm hQuad] := @mk2_6_16_average_hessian_bounds R m k K A c M
  (fun r => hM _) (fun r v => hc _ v) hA.
exists A; split=> //; split=> //.
split; last by move=> u w; exact: (hA [tuple u; w]).
move=> w.
have [L [hL hEq]] := hD w.
have hSeg := @mk2_6_16_bounded_hessian_segment R m k dF Hess s t w L M hM0 hM hL hEq.
have hAvg := hA [tuple (t-s); w].
have h := EFin_inj (measure_integral_unique hSeg hAvg).
by rewrite h (elliptic_form_symmetric_bilinear A).2.
Qed.
Theorem mk2_6_16_bounded_hessian_average (dF : H -> Hom H R^o) (Hess : H -> B)
    (s t : H) (c M : R) :
  0 <= M ->
  (forall z, (opnorm (Hess z) <= M%:E)%E) ->
  (forall z v, c*(N v)^+2 <= elliptic_form_value (Hess z) v v) ->
  (forall w, exists L : H -> Hom H R^o,
    (forall z, has_norm_differential N NS setT (fun q => dF q w) z (L z)) /\
    forall z v, L z v = elliptic_form_value (Hess z) v w) ->
  exists A : B, (opnorm A <= M%:E)%E /\
    (forall v, c*(N v)^+2 <= elliptic_form_value A v v) /\
    forall w, dF t w-dF s w = elliptic_form_value A w (t-s).
Proof.
move=> hM0 hM hc hD.
have [A [hA [hQ [hSegment _]]]] :=
  @mk2_6_16_bounded_hessian_average_integrals dF Hess s t c M hM0 hM hc hD.
by exists A.
Qed.
End BoundedHessianAverage.
