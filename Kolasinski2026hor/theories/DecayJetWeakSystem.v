(** Kolasiński, Lemma 10.5, equation (jc:linear).
    The actual two Dirichlet comparisons give one uniformly elliptic
    homogeneous equation on the common ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner EllipticRankOneBounds InnerProductUP InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  NormDifferentialUP NormDifferentialSubtraction CurrentMapDifferential
  Hom Bilinear SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticLegendreSufficiency
  RegularityEquationRestrict HoStatement Distributions MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureSubsetIntegral RealSubsetIntegralAgreement SubsetIntegralAlmostZero PartialFunctionUP
  EuclideanLebesgueDimensions LebesgueScalarMeasure SummableRealFunctionUP.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import DecayCommonComparisonFamily DecayComparisonRestriction
  DecayJetLinearEquation ComparisonLoneEstimate Ellipticity LegendreSet DirichletSignedWeakEquation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetWeakSystem.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R l).
Local Notation HP := (@euclidean_hom_inner_productP R m l).
Local Notation T := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation NH := (inner_norm HP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GY := (inner_norm_real_norm JP).
Local Notation GH := (inner_norm_real_norm HP).
Local Notation U r := ([set x : T | NX (x-0) < r]).
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation D r f := (@current_map_differential R m l (U r) f).
Local Notation op := (@symmetric_operator_norm R H R^o NH GH.1 (fun z : R^o => `|z|) 2).
Local Notation Lap := (@mk2_6_5_laplacian_form R m l).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Local Notation pair := (@elliptic_form_value R H).
Local Notation eps := (sval (cid (@mk2_6_14_lone_nonlinear_comparison R k l))).
Variables (kappa C Gamma0 : R) (Gamma : nat -> R) (K : R -> R)
  (dPhi dG : H -> Hom H R^o) (Hess : H -> A).
Variables (g : X -> Y) (v : R -> X -> Y) (F : R -> X -> H).
Local Notation solution r :=
  (@mk2_9_23_comparison_solution_data R k l Gamma0 Gamma dPhi dG r (U r) (hU r) g (v r) (F r)).
Local Notation grade r := (D r (v r)).
Local Notation zero_source := (fun _ : X => (0:H)).

Theorem mk2_10_5_weak_system_of_comparisons (r a : R) :
  0 < r -> r <= a ->
  @mk2_9_23_common_area_comparison_data R k l kappa C Gamma0 Gamma K dPhi dG Hess ->
  solution r -> solution a ->
  exists B : X -> A,
    (forall x u w, is_measure_subset_integral (@lebesgue_scalar_measure R) `[0,1]
      (real_total_integrand (fun t => pair (Hess (grade a x+t*:(grade r x-grade a x))) u w))
      (pair (B x) u w)%:E) /\
    (forall x, mk2_6_19_W (1/4) 4 (B x)) /\
    (forall x, is_strongly_elliptic_form (B x)) /\
    regularity_weak_equation (U r) B zero_source (fun x => v r x-v a x).
Proof.
have half_shift (q : R) : q-(1/2)*q=(1/2)*q by lra.
move=> r0 ra [_ [_ [_ [_ [_ [close [_ [derivative _]]]]]]]] local larger.
have [smooth_r [_ [_ [_ [action_r _]]]]] := local.
have [smooth_a [_ [sob_a [_ [action_a _]]]]] := larger.
have [_ [action_a' actual_a]] :=
  @mk2_9_23_restrict_smooth_comparison R m l (v a) dG a r ra smooth_a sob_a action_a.
have measured := @gt_ball_lebesgue_measurable R m (0:T) r.
have [_ [ep _]] := svalP (cid (@mk2_6_14_lone_nonlinear_comparison R k l)).
have eps_half := (andP ep).2.
have half_lt_one : (1/2 : R) < 1 by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n.
have bound z : (op (Hess z) <= (2:R)%:E)%E.
  have eps1 := le_lt_trans eps_half half_lt_one.
  have b := (@mk2_6_9_form_perturbation R m l (Hess z) eps (ltW (andP ep).1) eps1 (close z)).2.
  apply: le_trans b _; rewrite lee_fin.
  change (is_true (1+eps <= 1+1)).
  by rewrite lerD2l; exact: ltW eps1.
have diagonal z u : (1/2)*(NH u)^+2 <= pair (Hess z) u u.
  have b := @elliptic_form_value_bound R H NH GH (Hess z-Lap)%R eps (close z) u u.
  have /andP[lower _] := (eq_ind _ is_true b _ (ler_norml _ _)).
  have diff : pair (Hess z-Lap)%R u u = pair (Hess z) u u-(NH u)^+2.
    change (pair (Hess z) u u-pair Lap u u = pair (Hess z) u u-(NH u)^+2).
    by rewrite mk2_6_5_laplacian_form_value inner_norm_sqr.
  have scaled := ler_wpM2r (sqr_ge0 (NH u)) eps_half.
  rewrite diff -mulrA -expr2 lerBrDl in lower.
  rewrite -half_shift.
  apply: le_trans _ lower.
  by rewrite lerD2l lerN2.
have [B [integrals [Bop [Bdiag linear]]]] :=
  @mk2_10_5_averaged_hessian_equation R m l (U r) (hU r) dG Hess (grade r) (grade a) (1/2) 2
    measured (ler0n R 2) bound diagonal derivative action_r action_a'.
have rank_bound x (u : X) (w : Y) :
    (1/2)*(inner_norm IP u)^+2*(inner_norm JP w)^+2 <=
      pair (B x) (@euclidean_rank_one_hom R m l u w) (@euclidean_rank_one_hom R m l u w).
  by rewrite -mulrA -elliptic_rank_one_norm_squared; exact: Bdiag.
exists B; split; first exact integrals.
split.
- move=> x; apply/(mk2_6_19_ho_legendre_set _ _ _); split.
  + exists (1/2); split; first by lra.
    exact: rank_bound x.
  apply: le_lt_trans (Bop x) _.
  by rewrite lte_fin ltr_nat.
split.
- move=> x; exists (1/2); apply/elliptic_legendre_hadamard_equivalence; split.
  + by rewrite divr_gt0 ?ltr0n.
  exact: rank_bound x.
move=> theta test_theta.
have [p p_value] := @mk2_6_11_realize_elliptic_system_test R m l (U r) (hU r) theta test_theta.
have e := linear p.
pose value := @distribution_value R X Y NX NY GX GY (U r) (hU r).
have value0 : value 0 p = 0 by rewrite (lin0 (hom_linear value)) hom_zeroE.
change (is_elliptic_energy (U r `&` U r) B
    (D r (@distribution_test_value R X Y NX NY GX GY (U r) (hU r) p))
    (fun x => grade r x-grade a x) (- value 0 p)) in e.
have scalar_zero : (- (0:R^o)) = 0 by rewrite oppr0.
rewrite setIid p_value value0 scalar_zero in e.
have gradient x (inside : U r x) : D r (fun y => v r y-v a y) x = grade r x-grade a x.
  apply: current_map_differential_unique.
  exact: (norm_differential_subtract
    (@inner_norm_real_norm R X _ IP) (@inner_norm_real_norm R Y _ JP)
    (@current_map_differential_actual R m l (U r) (v r) smooth_r x inside) (actual_a x inside)).
exists 0; split.
- rewrite /is_elliptic_energy in e *.
  refine (@real_subset_integral_agreement R T Leb (U r)
    (fun x => pair (B x) (D r theta x) (grade r x-grade a x))
    (fun x => pair (B x) (D r (fun y => v r y-v a y) x) (D r theta x)) 0%:E _ e).
  move=> x inside; rewrite (gradient x inside).
  exact: (elliptic_form_symmetric_bilinear (B x)).2.
apply: (@subset_integral_almost_zero R T Leb measure_Leb (U r)).
apply/(measure_almost_everywhere_on_implication _ _ _).
apply: (@measure_almost_everywhere_mono R T Leb measure_Leb setT _ _ (measure_almost_everywhere_true measure_Leb))=> x _ _.
change (partial_function_graph
  (real_total_integrand (fun y : T => @euclidean_hom_inner_product R m l 0 (D r theta y))) x 0%E).
by rewrite real_total_integrand_graph (bil0l (inner_bilinear HP)).
Qed.

End DecayJetWeakSystem.
