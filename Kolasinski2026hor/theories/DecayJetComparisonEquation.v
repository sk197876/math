(** Kolasiński, Lemma 10.5, equations (jc:linear) and (jc:smallness).
    Use the same averaged Hessian in both the weak equation
    and the scaled smallness estimate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness RealNormUP
  CoveringFamilyUP MetricClosedBalls CurrentMapDifferential
  NormRegularity RegularityStatement ContinuousMultilinearSealed ContinuousMultilinearNorm SymmetricForms
  EllipticSystemForms FrozenSystemStatements RegularityEquationRestrict
  MeasureSubsetIntegral LebesgueScalarMeasure SummableRealFunctionUP RealPower.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import DecayCommonComparisonFamily DecayJetWeakSystem
  DecayJetComparisonSmallness LegendreSet.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetComparisonEquation.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R l).
Local Notation T := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GY := (inner_norm_real_norm JP).
Local Notation U r := ([set x : T | NX (x-0) < r]).
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation D r f := (@current_map_differential R m l (U r) f).
Local Notation K s := (@metric_closed_ball R T (0%R:T) (2*s)).
Local Notation second r f x := (@ContinuousMultilinear.norm R 2%N X Y NX NY GX GY
  (@regularity_jet R m Y _ JP (U r) f 2%N x)).
Local Notation zero_source := (fun _ : X => (0:H)).
Variables (kappa C Gamma0 : R) (Gamma : nat -> R) (Cauchy : R -> R)
  (dPhi dG : H -> Hom H R^o) (Hess : H -> A).
Variables (g : X -> Y) (v : R -> X -> Y) (F : R -> X -> H).
Local Notation solution r :=
  (@mk2_9_23_comparison_solution_data R k l Gamma0 Gamma dPhi dG r (U r) (hU r) g (v r) (F r)).
Local Notation grad r := (D r (v r)).

Theorem mk2_10_5_small_comparison_equation (s t Lambda eps : R) :
  0 < s -> s <= t -> 0 <= Lambda -> C * m%:R * Lambda <= eps ->
  @mk2_9_23_common_area_comparison_data R k l kappa C Gamma0 Gamma Cauchy dPhi dG Hess ->
  solution (32*s) -> solution (32*t) ->
  (forall z, K s z -> (32*s)*second (32*s) (v (32*s)) z <= Lambda) ->
  (forall z, K t z -> (32*t)*second (32*t) (v (32*t)) z <= Lambda) ->
  let r := 32*s in let a := 32*t in
  exists (B : X -> A) h,
    (forall x u z, is_measure_subset_integral (@lebesgue_scalar_measure R) `[0,1]
      (real_total_integrand (fun theta => elliptic_form_value
        (Hess (grad a x+theta*:(grad r x-grad a x))) u z))
       (elliptic_form_value (B x) u z)%:E) /\
    (forall x, mk2_6_19_W (1/4) 4 (B x)) /\
    (forall x, is_strongly_elliptic_form (B x)) /\
    regularity_weak_equation (U r) B zero_source (fun x => v r x-v a x) /\
    elliptic_coefficient_holder_bound (K s) B (1/2) h /\
    real_power (2*s) (1/2)*h <= eps.
Proof.
move=> s0 st Lambda0 threshold data left right D2v D2w r a.
have t0 := lt_le_trans s0 st.
have r0 : 0 < r by rewrite /r mulr_gt0 ?ltr0n.
have ra : r <= a by rewrite /r /a ler_pM2l ?ltr0n.
have sb : 2*s < r by rewrite /r ltr_pM2r ?ltr_nat.
have wide : K s `<=` K t.
  move=> z near; apply: le_trans near _.
  exact (@ler_wpM2l R 2 (ler0n R 2) _ _ st).
have in_r : K s `<=` U r.
  move=> z nearby; apply: le_lt_trans _ sb.
  by move: nearby; rewrite /metric_closed_ball /= inner_metric_distanceE sub0r inner_normN subr0.
have in_a : K s `<=` U a by move=> z near; exact: lt_le_trans (in_r z near) ra.
have [B [integrals [bound [strong weak_eq]]]] :=
  @mk2_10_5_weak_system_of_comparisons R k l kappa C Gamma0 Gamma Cauchy dPhi dG Hess g v F r a
    r0 ra data left right.
have [smooth_s _] := left.
have [smooth_t _] := right.
have [_ [C0 [_ [_ [_ [_ [hessian _]]]]]]] := data.
have root_le : Num.sqrt (m%:R:R) <= m%:R.
  rewrite -(ler_sqr (sqrtr_ge0 _) (ler0n R m)) sqr_sqrtr ?ler0n // expr2.
  by rewrite -{1}(mulr1 m%:R) ler_wpM2l ?ler0n ?ler1n.
have algebra : C*Num.sqrt (m%:R:R)*Lambda <= eps.
  apply: le_trans _ threshold.
  exact: (@ler_wpM2r R Lambda Lambda0 _ _ (@ler_wpM2l R C (ltW C0) _ _ root_le)).
have Hess_bound z : K s z ->
    second r (v r) z <= Lambda/(32*s) /\ second a (v a) z <= Lambda/(32*s).
  move=> Kz; split.
  - rewrite ler_pdivlMr ?r0 // mulrC; exact: D2v.
  rewrite ler_pdivlMr ?r0 // mulrC.
  have n0 : 0 <= second a (v a) z.
    exact: (real_seminorm_nonnegative (continuous_multilinear_norm_is_norm GY
      (@ContinuousMultilinear.laws R 2%N X Y NX NY GX GY)).1 _).
  exact: (le_trans (@ler_wpM2r R _ n0 _ _ ra) (D2w z (wide z Kz))).
have [h bounds] :=
  @mk2_10_5_comparison_coefficient_smallness R m l (U r) (U a) (v r) (v a) Hess B s C Lambda eps
    s0 (ltW C0) Lambda0 algebra in_r in_a (smooth_s 2%N) (smooth_t 2%N) Hess_bound hessian integrals.
by exists B,h; repeat first [assumption | split].
Qed.

End DecayJetComparisonEquation.
