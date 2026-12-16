(** Kolasiński, Lemma 10.5, equation for the difference of the
    comparison solutions. Average the Hessian on the segment
    joining their gradients and subtract the two weak equations. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import Bilinear GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm InnerMetric HilbertFormCompactness RealNormUP RealMetricBackground MetricProductBackground
  NormDifferentialUP CurrentMapDifferential SymmetricForms SymmetricOperatorNorm EllipticSystemForms
  Distributions EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureSubsetIntegral RestrictedIntegralIdentity RealSubsetIntegralAgreement SummableRealFunctionUP
  SummableRealArithmetic LebesgueScalarMeasure BorelFunctionUP.
From MK2 Require Import EllipticOperators EnergyHessianAverageFamily.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetLinearEquation.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation XP := (@euclidean_inner_productP R m).
Local Notation YP := (@euclidean_inner_productP R k).
Local Notation HP := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm XP).
Local Notation NY := (inner_norm YP).
Local Notation NH := (inner_norm HP).
Local Notation hX := (inner_norm_real_norm XP).
Local Notation hY := (inner_norm_real_norm YP).
Local Notation hH := (inner_norm_real_norm HP).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation op := (@symmetric_operator_norm R H R^o NH hH.1 NS 2).
Local Notation T := (inner_metric_space XP).
Local Notation W := (inner_metric_space HP).
Local Notation P := (metric_product W W).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Variables (U : set T) (hU : forall x, U x -> norm_domain_interior NX U x).
Local Notation DT := (@distribution_test_space R X Y NX NY hX hY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY hX hY U hU).
Local Notation value := (@distribution_value R X Y NX NY hX hY U hU).
Local Notation grad theta := (@current_map_differential R m k U (tv theta)).
Local Notation mu := (measure_restrict Leb U).
Local Notation measure_mu := (measure_restrict_is_measure measure_Leb U).
Local Notation nonlinear := (@mk2_6_2_L_action R m k U hU U).
Local Notation linear := (@mk2_6_2_T_action R m k U hU U).
Local Notation pair := (@elliptic_form_value R H).
Variables (dG : H -> Hom H R^o) (Hess : H -> A) (F G : X -> H) (c M : R).

Theorem mk2_10_5_averaged_hessian_equation :
  measure_measurable Leb U -> 0 <= M ->
  (forall z, (op (Hess z) <= M%:E)%E) ->
  (forall z v, c*(NH v)^+2 <= pair (Hess z) v v) ->
  (forall w, exists L : H -> Hom H R^o,
    (forall z, has_norm_differential NH NS setT (fun q => dG q w) z (L z)) /\
    forall z v, L z v = pair (Hess z) v w) ->
  nonlinear dG F 0 -> nonlinear dG G 0 ->
  exists B : X -> A,
    (forall x u w, is_measure_subset_integral (@lebesgue_scalar_measure R) `[0,1]
      (real_total_integrand (fun t => pair (Hess (G x+t*:(F x-G x))) u w))
      (pair (B x) u w)%:E) /\
    (forall x, (op (B x) <= M%:E)%E) /\
    (forall x v, c*(NH v)^+2 <= pair (B x) v v) /\
    linear B (fun x => F x-G x) 0.
Proof.
move=> measured_U M0 bound coercivity derivative first_equation second_equation.
have [avg [_ [operator_bound [lower [segment integrate]]]]] :=
  @mk2_6_16_borel_averaged_hessian_family_with_integrals R m k dG Hess c M
    M0 bound coercivity derivative.
pose p (x : X) := ((G x,F x-G x) : P).
exists (fun x => avg (p x)); split; first by move=> x; exact: integrate (p x).
split; first by move=> x; exact: operator_bound (p x).
split; first by move=> x; exact: lower (p x).
move=> theta.
have as_integral f b := @restricted_integral_zero_extension_iff R T Leb measure_Leb U
  (real_total_integrand f) b%:E measured_U.
have first_test := first_equation theta.
have second_test := second_equation theta.
rewrite setIid in first_test second_test.
have difference := @real_total_integral_subtract R T mu measure_mu _ _ _ _
  ((as_integral _ _).2 first_test) ((as_integral _ _).2 second_test).
have difference_U := (as_integral _ _).1 difference.
rewrite subrr in difference_U.
rewrite /is_elliptic_energy setIid.
have zero_value : value 0 theta = 0 by rewrite (lin0 (hom_linear value)) hom_zeroE.
rewrite zero_value oppr0.
apply: (real_subset_integral_agreement _ difference_U)=> x _.
have hx := segment (p x) (grad theta x).
by rewrite /p /= [G x+(F x-G x)]addrC subrK in hx.
Qed.

End DecayJetLinearEquation.
