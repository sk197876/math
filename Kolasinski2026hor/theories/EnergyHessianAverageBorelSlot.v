(** MK2, Lemma 6.16, pp. 21–22.
    The integral of an actual Hessian slot is Borel in the
    two segment parameters, by bounded convergence of the
    continuous integrals of the directional difference quotients. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanHomInnerCharts
  InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP NormMetric
  RealMetricBackground MetricProductBackground LocalUniquenessExample
  NormDifferentialUP NormDifferentialDirectional NormedPuncturedSequenceLimit
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms
  BorelFunctionUP BorelFunctionBasic BorelPointwiseLimits
  LebesgueScalarMeasure LebesgueCharacteristicQuotients
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralUniqueness MeasureSubsetIntegral RestrictedIntegralIdentity
  MeasureAlmostUP MeasureAlmostBasic PartialExtendedOrderLoci PartialAbsolutePartsGraph
  MeasureBoundedConvergence PartialDominatedConvergence ExtendedRealOrderLimit RealErrorOrderLimit
  FiniteMeasureBoundedNorm SummableRealFunctionUP VectorDaniellPairingMeasurability.
From MK2 Require Import EnergyHessianSlotIntegral.
From MK2 Require Import EnergyHessianQuotientBound EnergyHessianLineIntegralContinuity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BorelHessianSlot.
Variables (R : realType) (m k : nat).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hH).
Local Notation hN := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation B := (S_m H R^o 2).
Local Notation opnorm := (@symmetric_operator_norm R H R^o N hN.1 NS 2).
Local Notation E := (real_norm_metric_space hN).
Local Notation T := (real_line_metric R).
Local Notation Tnorm := (real_norm_metric_space GS).
Local Notation P := (metric_product E E).
Local Notation I := ([set t : T | (t : R) \in `[0,1]]).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation hLeb := (@lebesgue_scalar_is_measure R).
Local Notation nu := (measure_restrict Leb I).
Local Notation hnu := (measure_restrict_is_measure hLeb I).
Local Notation Int f a := (is_measure_integral nu (real_total_integrand f) a%:E).

Variables (dF : H -> Hom H R^o) (Hess : H -> B) (M : R).
Hypotheses (hM0 : 0 <= M) (hM : forall z, (opnorm (Hess z) <= M%:E)%E).
Variables (u w : H) (L : H -> Hom H R^o).
Hypotheses
  (hD : forall z, has_norm_differential N NS setT (fun q => dF q w) z (L z))
  (hL : forall z v, L z v = elliptic_form_value (Hess z) v w).

Theorem mk2_6_16_hessian_average_slot_borel :
  exists b : P -> T, is_borel_function b /\
  forall a : P, is_measure_subset_integral Leb I (real_total_integrand
    (fun t : T => elliptic_form_value (Hess (a.1+t*:a.2)) u w)) (b a)%:E.
Proof.
pose e (j : nat) := ((j.+1%:R : R)^-1).
pose q j (z : H) := (e j)^-1*(dF (z+(e j)*:u) w-dF z w).
pose C := M*N u*N w.
pose D j := 2*(e j)^-1*(M*N w).
have he j : 0 < e j by rewrite /e invr_gt0 ltr0n.
have hD0 j : 0 <= D j.
  have heI : 0 <= (e j)^-1 by rewrite invr_ge0 ltW //; exact: he.
  apply: mulr_ge0 (mulr_ge0 (ler0n R 2) heI) _.
  exact: mulr_ge0 hM0 (inner_norm_nonnegative hH w).
have hq j z : `|q j z| <= C.
  exact: (@mk2_6_16_first_variation_quotient_bound R m k dF Hess M hM0 hM w L hD hL _ z u (he j)).
have hqLip j z y : `|q j z-q j y| <= D j*N (z-y).
  exact: (@mk2_6_16_first_variation_quotient_lipschitz R m k dF Hess M hM0 hM w L hD hL _ u z y (he j)).
have hJ j := @mk2_6_16_continuous_segment_integral R H N hN
  (q j) C (D j) (hD0 j) (hq j) (hqLip j).
have [J hJs] := choice hJ.
pose g (a : P) (t : T) := elliptic_form_value (Hess (a.1+t*:a.2)) u w.
have hI := @lebesgue_closed_test_interval_measurable R 0 1.
have hb a : exists y, Int (g a) y.
  have [y hy] := @mk2_6_16_hessian_slot_on_line R m k dF Hess a.1 a.2 u w L M hM0 hM hD hL.
  exists y; exact: ((@restricted_integral_zero_extension_iff R T Leb hLeb I _ _ hI).2 hy).
have [b hB] := choice hb.
have hMass : nu setT = 1%:E by rewrite /measure_restrict setIT lebesgue_scalar_segment ?ler01 ?subr0.
have hConst : is_measure_summable nu (real_total_integrand (fun _ : T => C)).
  exists C.
  have hi := @finite_measure_constant_integral R T nu hnu 1 C hMass.
  rewrite mulr1 in hi.
  apply: (measure_integral_graph_equivalent _ hi)=> x z.
  by rewrite real_total_integrand_graph.
have hPoint a t : (fun j => (q j (a.1+t*:a.2) : T)) @ \oo --> (g a t : T).
  have hDir := norm_differential_directional_limit hN GS (hD (a.1+t*:a.2)) u.
  have hSeq := @punctured_norm_limit_reciprocal_sequence R R^o NS GS
    (fun d => d^-1 *: (dF (a.1+t*:a.2+d*:u) w-dF (a.1+t*:a.2) w))
    (L (a.1+t*:a.2) u) hDir.
  rewrite hL in hSeq.
  apply: (@continuous_cvg nat Tnorm T _ _
    (fun j => (q j (a.1+t*:a.2) : Tnorm)) (fun v : Tnorm => (v : T)) (g a t)).
  - exact: (@scalar_norm_to_line_continuous R (g a t)).
  exact: hSeq.
have hOrder (f : nat -> T) (z : T) : f @ \oo --> z ->
    extended_order_limit (fun j => (f j)%:E) z%:E.
  move=> h; apply: real_error_extended_order_limit=> r hr.
  have hBalls := (@cvg_ballP R [the pseudoMetricType R of T] nat eventually
    (@filter_filter nat eventually eventually_filter) f z).1 h r hr.
  rewrite /eventually /filter_from in hBalls.
  move: hBalls=> [j _ hj]; exists j=> i hi.
  have he' := hj i hi.
  by rewrite ballEmdist /= real_line_metric_distanceE distrC in he'.
have hLim a : (fun j => J j a) @ \oo --> (b a : T).
  pose f j (t : T) := q j (a.1+t*:a.2).
  have hDom j : measure_almost_everywhere nu (partial_extended_le_locus
      (partial_extended_function_absolute_value (real_total_integrand (f j)))
      (real_total_integrand (fun _ : T => C))).
    apply: (@measure_almost_everywhere_mono R T nu hnu _ _ _ (measure_almost_everywhere_true hnu))=> t _.
    exists (`|f j t|)%:E,C%:E; split.
    - exists (f j t)%:E; split; first by apply/real_total_integrand_graph.
      by rewrite abse_EFin.
    by split; [apply/real_total_integrand_graph | rewrite lee_fin; exact: hq].
  have hCvg : measure_almost_everywhere nu (partial_extended_convergence_locus
      (fun j => real_total_integrand (f j)) (real_total_integrand (g a))).
    apply: (@measure_almost_everywhere_mono R T nu hnu _ _ _ (measure_almost_everywhere_true hnu))=> t _.
    exists (fun j => (f j t)%:E),(g a t)%:E; split.
    - by move=> j; apply/real_total_integrand_graph.
    split; first by apply/real_total_integrand_graph.
    exact: hOrder (hPoint a t).
  have [v [errors [l [hv [hl [_ [_ hLim]]]]]]] := @measure_bounded_convergence R T nu hnu
    _ _ _ hConst (fun j => ((hJs j).2 a).1) (hB a).1 hDom hCvg.
  have ev : v = (fun j => J j a).
    apply: funext=> j; exact: EFin_inj (measure_integral_unique (hv j) ((hJs j).2 a)).
  have el : l = b a := EFin_inj (measure_integral_unique hl (hB a)).
  rewrite ev el in hLim.
  apply: real_line_cvg_eps=> r hr; exact: extended_finite_order_limit_error hLim hr.
exists b; split.
- apply: (@borel_functions_pointwise_closed R P T J (fun a => (b a : T))).
  + by move=> j; exact: continuous_borel_function (hJs j).1.
  exact: hLim.
move=> a; exact: ((@restricted_integral_zero_extension_iff R T Leb hLeb I _ _ hI).1 (hB a)).
Qed.
End BorelHessianSlot.
