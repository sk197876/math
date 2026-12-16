(** MK2, Lemma 6.14, p. 20. The averaged Hessian remainder. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanHomInnerCharts
  InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP RealMetricBackground
  SymmetricForms SymmetricOperatorNormUP SymmetricOperatorNorm EllipticSystemForms
  LebesgueScalarMeasure MeasureUP MeasureSubsetIntegral MeasureIntegralUP
  RealSubsetIntegralGraph SummableRealFunctionUP SummableRealArithmetic MeasureIntegralUniqueness
  ScalarBetaMoment ScalarBetaCoefficient ScalarUnitMixedPower EllipticFiniteTestIntegrals VectorDaniellPairingMeasurability
  TensorUP Bilinear EllipticTwoForm SegmentAverage NormClassOneUP NormClassZeroTopology
  NormMetric NormMetricScaleContinuity NormedStieltjesUnique StieltjesLebesgueInduced
  CurveArcLength LebesgueContinuousDegenerateIntegral LocalUniquenessExample NormedStieltjesLaws
  EuclideanInnerProduct InnerMetric NormDifferentialUP Distributions CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureRestriction RestrictedIntegralIdentity
  RealSubsetIntegralAgreement ContinuousRealDual LinearSubspaceRepresentationUP.
From MK2 Require Import EllipticOperators.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HessianRemainder.
Variables (R : realType) (m k : nat).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hH).
Local Notation hN := (inner_norm_real_norm hH).
Local Notation NR := (fun t : R^o => `|t|).
Local Notation B := (S_m H R^o 2).
Local Notation opnorm := (@symmetric_operator_norm R H R^o N hN.1 NR 2).
Local Notation T := (real_line_metric R).
Local Notation I := [set t : T | (t : R) \in `[0,1]].
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation hm := (@lebesgue_scalar_is_measure R).

Local Lemma integrate_affine_weights (c d : R) :
  is_measure_subset_integral mu I
    (real_total_integrand (fun t => t*c + (1-t)*d)) ((c+d)/2)%:E.
Proof.
have hLeft := @scalar_beta_moment R 0 1.
have hRight := @scalar_beta_moment R 1 0.
have eLeft : @scalar_unit_mixed_power R 0 1 = (fun t : T => t).
  by apply: funext=> t; rewrite /scalar_unit_mixed_power expr0 expr1 mul1r.
have eRight : @scalar_unit_mixed_power R 1 0 = (fun t : T => 1-t).
  by apply: funext=> t; rewrite /scalar_unit_mixed_power expr0 expr1 mulr1.
rewrite eLeft /scalar_beta_coefficient add0n !factS fact0 !muln1 mul1r in hLeft.
rewrite eRight /scalar_beta_coefficient addn0 !factS fact0 !muln1 mul1r in hRight.
pose restrict (f : T -> R) t := if pselect (I t) then f t else 0.
have hRestrict f a := @real_subset_integral_total R T mu I f (restrict f) a.
have hOn f t : I t -> restrict f t = f t.
  by move=> ht; rewrite /restrict; case: pselect.
have hOff f t : ~ I t -> restrict f t = 0.
  by move=> ht; rewrite /restrict; case: pselect.
have hL := real_total_integral_scale hm c ((hRestrict _ _ (hOn _) (hOff _)).1 hLeft).
have hR := real_total_integral_scale hm d ((hRestrict _ _ (hOn _) (hOff _)).1 hRight).
have hAdded := real_total_integral_add hm hL hR.
rewrite -mulrDl div1r in hAdded.
apply: (hRestrict _ _ (hOn _) (hOff _)).2.
suff -> : restrict (fun t => t*c + (1-t)*d) =
    (fun t => c*restrict (fun s => s) t + d*restrict (fun s => 1-s) t) by exact hAdded.
apply: funext=> t; rewrite /restrict; case: pselect=> ht.
  by rewrite [t*c]mulrC [(1-t)*d]mulrC.
by rewrite !mulr0 addr0.
Qed.

(** Source for [mk2_6_14_average_hessian_bound]: Lemma 6.14,
    p. 20, equation (6). Integrate the operator bound of the
    Hessian along the segment of gradients in the two unit slots. *)
Theorem mk2_6_14_average_hessian_bound (Hess : H -> B) (u v w : H)
    (A : B) (Lambda : R) :
  0 <= Lambda ->
  (forall z z', (opnorm (Hess z - Hess z')%R <= (Lambda * N (z-z')%R)%:E)%E) ->
  (forall s : 2.-tuple H,
    is_measure_subset_integral mu I (real_total_integrand
      (fun t => (Hess (t*:v + (1-t)*:u) - Hess w) s)) (A s)%:E) ->
  (opnorm A <= (Lambda * (N (v-w) + N (u-w)) / 2)%:E)%E.
Proof.
move=> hLambda hLip hAverage.
apply/symmetric_operator_norm_bound=> s hs.
pose F (t : T) := (Hess (t*:v + (1-t)*:u) - Hess w) s.
pose G (t : T) := t*(Lambda*N (v-w)) + (1-t)*(Lambda*N (u-w)).
pose F0 (t : T) := if pselect (I t) then F t else 0.
pose G0 (t : T) := if pselect (I t) then G t else 0.
have hF := @real_subset_integral_total R T mu I F F0 (A s)%:E.
have hG := @real_subset_integral_total R T mu I G G0
  ((Lambda*N (v-w) + Lambda*N (u-w))/2)%:E.
have hFi : is_measure_integral mu (real_total_integrand F0) (A s)%:E.
  apply: (hF _ _).1 (hAverage s); by move=> t ht; rewrite /F0; case: pselect.
have hGi : is_measure_integral mu (real_total_integrand G0)
    ((Lambda*N (v-w) + Lambda*N (u-w))/2)%:E.
  apply: (hG _ _).1 (integrate_affine_weights _ _);
    by move=> t ht; rewrite /G0; case: pselect.
have hBound t : `|F0 t| <= G0 t.
  rewrite /F0 /G0; case: pselect=> ht; last by rewrite normr0.
  have /andP [ht0 ht1] : 0 <= t <= 1 by exact: ht.
  have hUpper := symmetric_operator_norm_upper hN.1 NR
    (Hess (t*:v + (1-t)*:u) - Hess w) hs.
  have h := le_trans hUpper (hLip (t*:v + (1-t)*:u) w).
  rewrite lee_fin in h.
  apply: le_trans h _.
  have e : t*:v + (1-t)*:u - w = t*:(v-w) + (1-t)*:(u-w).
    have hOne : t + (1-t) = 1 by ring.
    by rewrite !scalerBr addrACA -opprD -scalerDl hOne scale1r.
  rewrite e; apply: le_trans (ler_wpM2l hLambda (inner_norm_triangle hH _ _)) _.
  have ht1' : 0 <= 1-t by rewrite subr_ge0.
  rewrite !inner_normZ (ger0_norm ht0) (ger0_norm ht1') /G.
  by rewrite mulrDr !(mulrCA Lambda).
have [a [ha hAbs]] := real_total_dominated_integral hm hFi.1 hGi hBound.
have -> : (A s : R) = a := EFin_inj (measure_integral_unique hFi ha).
by rewrite mulrDr.
Qed.
Local Lemma segment_average_lebesgue (g : R -> R) :
  norm_class_zero NR NR setT g ->
  is_measure_subset_integral mu I (real_total_integrand g) (segment_average g)%:E.
Proof.
move=> hg.
pose GS := @scalar_absolute_value_norm R.
have hRegular : segment_regular g by exists setT; split.
have hCont : continuous (g : T -> T).
  move=> t.
  have hLocal := @norm_class_zero_continuous_at R R^o R^o NR NR
    GS GS setT g t hg Logic.I.
  exact: (continuous_comp (continuous_comp
    (@scalar_line_to_norm_continuous R t) hLocal)
    (@scalar_norm_to_line_continuous R (g t))).
have hA := segment_averageP hRegular.
have hB := normed_stieltjes_scalar_agreement
  (@identity_locally_finite_variation R) hCont ler01.
have hEq := normed_stieltjes_integral_unique GS hA hB.
rewrite hEq.
exact: lebesgue_continuous_segment_integral_including_diagonal hCont ler01.
Qed.

(** The form averages in Lemmas 6.14 and 6.16, pp. 20–21.
    Integrating the two-slot evaluations gives a symmetric bilinear
    form and hence an actual symmetric two-form. *)
Theorem mk2_6_14_average_hessian_form (K : R -> B) :
  (forall s t : H, norm_class_zero NR NR setT
    (fun r => elliptic_form_value (K r) s t)) ->
  exists A : B, forall s : 2.-tuple H,
    is_measure_subset_integral mu I (real_total_integrand (fun t => K t s)) (A s)%:E.
Proof.
move=> hCont.
pose f (s t : H) (r : R) := elliptic_form_value (K r) s t.
pose avg (s t : H) := segment_average (f s t).
have hReg s t : segment_regular (f s t) by exists setT; split; last exact: hCont.
have hLeft t : linear (fun s => (avg s t : R^o)).
  move=> a x y; rewrite /avg.
  have e : f (a*:x+y) t = (fun r => a * f x t r + f y t r).
    by apply: funext=> r; rewrite /f (bilDl (elliptic_form_symmetric_bilinear (K r)).1)
      (bilZl (elliptic_form_symmetric_bilinear (K r)).1).
  by rewrite e (segment_average_add (segment_regular_scale a (hReg x t)) (hReg y t))
    (segment_average_scale a (hReg x t)).
have hSym s t : avg s t = avg t s.
  rewrite /avg; congr (segment_average _); apply: funext=> r.
  exact: (elliptic_form_symmetric_bilinear (K r)).2.
have hRight s : linear (fun t => (avg s t : R^o)).
  move=> a x y; rewrite (hSym s (a*:x+y)) (hSym s x) (hSym s y).
  exact: hLeft.
have [A hA] := elliptic_two_form_exists (conj (conj hLeft hRight) hSym).
exists A=> /tupleP [x t].
case/tupleP: t=> y t; rewrite (tuple0 t).
change (is_measure_subset_integral mu I (real_total_integrand (f x y))
  (elliptic_form_value A x y)%:E).
rewrite hA /avg.
exact: (segment_average_lebesgue (hCont x y)).
Qed.
End HessianRemainder.

Section ComparisonDistributions.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation B := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hMeasure : measure_measurable Leb (U : set T)).
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation val := (@distribution_value R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (tv theta)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set T)).

Local Lemma comparison_integral_restrict (f : X -> R) b :
  is_measure_subset_integral Leb (U : set T) (real_total_integrand f) b%:E <->
  is_measure_integral mu (real_total_integrand f) b%:E.
Proof.
exact: iff_sym (@restricted_integral_zero_extension_iff R T Leb hLeb U
  (real_total_integrand f) b%:E hMeasure).
Qed.

Local Lemma comparison_distribution_ext (S S' : DD) :
  (forall theta, val S theta = val S' theta) -> S = S'.
Proof.
move=> h; apply: (subspace_representation_injective
  (continuous_real_dual_model_laws _)).
exact: hom_ext.
Qed.

(** The distribution identities in Lemma 6.14, p. 20, equation (4).
    The pointwise segment identity is tested against differentiated
    tests, and the coefficient sum splits by linearity of the integral. *)
Theorem mk2_6_14_distribution_linearisation (dF : H -> Hom H R^o)
    (Du Dv : X -> H) (A C : X -> B) (Lu Lv TA TC : DD) :
  @mk2_6_2_L_action R m k U hU U dF Du Lu ->
  @mk2_6_2_L_action R m k U hU U dF Dv Lv ->
  @mk2_6_2_T_action R m k U hU U A (fun x => Dv x - Du x) TA ->
  @mk2_6_2_T_action R m k U hU U C (fun x => Dv x - Du x) TC ->
  (forall x sigma, U x -> dF (Dv x) sigma - dF (Du x) sigma =
    elliptic_form_value (A x+C x) sigma (Dv x - Du x)) ->
  Lv - Lu = TA + TC /\ Lv - Lu - TA = TC.
Proof.
move=> hLu hLv hTA hTC hSegment.
have hEq : Lv - Lu = TA + TC.
  apply: comparison_distribution_ext=> theta.
  have hu := hLu theta; have hv := hLv theta.
  have ha := hTA theta; have hc := hTC theta.
  rewrite /is_elliptic_energy !setIid in ha hc.
  rewrite !setIid in hu hv.
  have hu' := (comparison_integral_restrict _ _).1 hu.
  have hv' := (comparison_integral_restrict _ _).1 hv.
  have ha' := (comparison_integral_restrict _ _).1 ha.
  have hc' := (comparison_integral_restrict _ _).1 hc.
  have hDifference := (comparison_integral_restrict _ _).2
    (real_total_integral_subtract hm hv' hu').
  have hSum := (comparison_integral_restrict _ _).2
    (real_total_integral_add hm ha' hc').
  have hCompare x : U x ->
      dF (Dv x) (grad theta x) - dF (Du x) (grad theta x) =
      elliptic_form_value (A x) (grad theta x) (Dv x - Du x) +
      elliptic_form_value (C x) (grad theta x) (Dv x - Du x).
    by move=> hx; rewrite hSegment // /elliptic_form_value sform_addE.
  have hDifference' := real_subset_integral_agreement hCompare hDifference.
  have hValues := EFin_inj (measure_integral_unique hDifference' hSum).
  rewrite (linearB (hom_as_linear val)) (linearD (hom_as_linear val))
    (linB (hom_eval_linear theta)) hom_addE.
  lra.
split; first exact hEq.
by rewrite hEq [TA+TC]addrC addrK.
Qed.
End ComparisonDistributions.
