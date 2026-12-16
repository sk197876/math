(** MK2, Lemma 6.16, pp. 21–22. The identity for the mixed
    energies, obtained from the two Euler–Lagrange actions. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormDifferentialUP
  CurrentMapDifferential EuclideanLebesgueDimensions MeasureRestriction Distributions
  MeasureUP MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralUniqueness MeasureIntegralAlmostEquality
  PartialFunctionUP RestrictedAlmostEverywhere RestrictedIntegralIdentity
  SummableRealFunctionUP SummableRealArithmetic EllipticSystemForms SymmetricForms Bilinear.
From MK2 Require Import EllipticOperators.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EnergyWeakIdentity.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).

Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation value := (@distribution_value R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (tv theta)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation integral f a :=
  (is_measure_integral mu (real_total_integrand f) (a%:E)).

Variables (dF : H -> Hom H R^o) (A : X -> S_m H R^o 2).
Variables (Du Dv Dw : X -> H).
Local Notation d x := (Dv x-Du x).
Local Notation e x := (Du x-Dw x).
Local Notation mix z theta := (fun x : T => elliptic_form_value (A x) (grad theta x) (z x)).
Local Notation calc z theta := (fun x : T => dF (z x) (grad theta x)).

(** The hypothesis on the representative of the averaged Hessian
    is the segment identity in the proof of 6.16. *)
Theorem mk2_6_16_weak_identity (S : DD) (theta : DT) (a b : R) :
  measure_measurable Leb (U : set T) ->
  @mk2_6_2_L_action R m k U hU U dF Dv S ->
  @mk2_6_2_L_action R m k U hU U dF Dw 0 ->
  measure_almost_everywhere mu
    [set x | forall t, dF (Dv x) t - dF (Dw x) t =
      elliptic_form_value (A x) t (Dv x - Dw x)] ->
  integral (mix (fun x => d x) theta) a ->
  integral (mix (fun x => e x) theta) b ->
  a = -b - value S theta.
Proof.
move=> hM hv hw hSegment ha hb.
have hLeb := @euclidean_lebesgue_is_measure R m.
have hm := measure_restrict_is_measure hLeb (U : set T).
have hIv := hv theta; rewrite setIid in hIv.
have hIw := hw theta; rewrite setIid linear0 oppr0 in hIw.
have hIntv := (@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hM).2 hIv.
have hIntw := (@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hM).2 hIw.
have hIntdiff := real_total_integral_subtract hm hIntv hIntw.
rewrite subr0 in hIntdiff.
have hSum := real_total_integral_add hm ha hb.
have hEq : measure_almost_equal mu
    (real_total_integrand (fun x => calc Dv theta x - calc Dw theta x))
    (real_total_integrand (fun x => mix (fun x => d x) theta x + mix (fun x => e x) theta x)).
  apply: (measure_almost_everywhere_mono hm _ hSegment)=> x hx.
  exists ((calc Dv theta x) - calc Dw theta x)%:E; split.
    by rewrite real_total_integrand_graph.
  rewrite real_total_integrand_graph.
  have eDe : d x + e x = Dv x - Dw x by rewrite addrA subrK.
  have eA : mix (fun y => d y) theta x + mix (fun y => e y) theta x =
      calc Dv theta x - calc Dw theta x.
    change (elliptic_form_value (A x) (grad theta x) (d x) +
      elliptic_form_value (A x) (grad theta x) (e x) =
      dF (Dv x) (grad theta x) - dF (Dw x) (grad theta x)).
    by rewrite -(bilDr (elliptic_form_symmetric_bilinear (A x)).1) eDe hx.
  by rewrite eA.
have hFinal := measure_integral_almost_equal hm hIntdiff hEq.
have he : a+b = - value S theta := EFin_inj (measure_integral_unique hSum hFinal).
have h := congr1 (fun t : R => t-b) he.
rewrite /= addrK in h.
by rewrite h [LHS]addrC.
Qed.
End EnergyWeakIdentity.
