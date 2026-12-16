(** Kolasiński, Lemma 9.19, equations (LGg), (THXg-v) and
    (off-X-terms). Split the actual frozen-Hessian action
    on the good base and its complement. Do the same for
    the homogeneous comparison equation and bound the
    two omitted integrals on each unit test. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP
  CurrentMapDifferential SymmetricForms SymmetricOperatorNorm EllipticSystemForms EuclideanLebesgueDimensions
  Distributions MeasureUP MeasureBasic MeasureRestriction MeasureFiniteClosure MeasureIntegralUP
  MeasureSubsetIntegral RestrictedIntegralIdentity NestedSubsetIntegralDifference SummableRealFunctionUP
  TotalScalarLpUP TotalLoneSummability.
From GT2001 Require Import MollificationLpRestriction.
From MK2 Require Import EllipticOperators NegativeNorms DecayEquationDefectHoles.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayBarycentreBaseSplit.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R k).
Local Notation HP := (@euclidean_hom_inner_productP R m k).
Local Notation T := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation NH := (inner_norm HP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GY := (inner_norm_real_norm JP).
Local Notation GH := (inner_norm_real_norm HP).
Local Notation op := (@symmetric_operator_norm R H R^o NH GH.1 (fun z : R^o => `|z|) 2).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Variables (U E : set T) (hU : forall x, U x -> norm_domain_interior NX U x).
Local Notation good := (U `&` E).
Local Notation omitted := (U `\` E).
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation value := (@distribution_value R X Y NX NY GX GY U hU).
Local Notation D theta := (@current_map_differential R m k U (tv theta)).
Local Notation I W f a := (is_measure_subset_integral Leb W (real_total_integrand f) a%:E).
Local Notation mu := (measure_restrict Leb U).
Local Notation measure_mu := (measure_restrict_is_measure measure_Leb U).

Local Lemma split_subset_integral (f : X -> R) (a : R) :
  measure_measurable Leb U -> measure_measurable Leb E -> I U f a ->
  exists b, I good f b /\ I omitted f (a-b).
Proof.
move=> measured_U measured_E whole.
have measured_good := measure_measurable_intersection measure_Leb measured_U measured_E.
have I_mu := (@restricted_integral_zero_extension_iff R T Leb measure_Leb U _ _ measured_U).2 whole.
have lp_f : total_scalar_lp mu (1:R)%:E f.
  by apply: (@summable_real_total_lone R T mu measure_mu); exists a.
have nested : measure_restrict mu good = measure_restrict Leb good.
  apply: funext=> B; rewrite /measure_restrict.
  congr (Leb _); apply/seteqP; split=> x.
  - by move=> [_ h].
  by move=> [[Ux Ex] Bx]; split=> //; repeat split.
have lp_good := (@gt_7_2_restriction_lp_bound R T mu measure_mu 1 (lexx 1) good
  (measure_restrict_measurable U measured_good) f lp_f).1.
rewrite nested in lp_good.
have [b ib] := @total_lone_summable_real R T (measure_restrict Leb good)
  (measure_restrict_is_measure measure_Leb good) f lp_good.
have I_good := (@restricted_integral_zero_extension_iff R T Leb measure_Leb good _ _ measured_good).1 ib.
exists b; split; first exact I_good.
have same : U `\` good = omitted.
  apply/seteqP; split=> x [Ux outside]; split=> // E_x.
  - by apply: outside; split.
  exact: outside E_x.2.
rewrite -same.
exact: (@nested_subset_integral_finite_difference R T Leb _ good U b a measure_Leb (fun x hx => hx.1) I_good whole).
Qed.

Variables (dG : H -> Hom H R^o) (Hess : X -> A) (Dg Du : X -> H) (S : DD) (mass : R).
Local Notation frozen theta := (fun x : X => elliptic_form_value (Hess x) (D theta x) (Dg x-Du x)).
Local Notation flux theta := (fun x : X => dG (Du x) (D theta x)).

Theorem mk2_9_19_barycentre_base_split :
  (0 < m)%N -> measure_measurable Leb U -> measure_measurable Leb E -> Leb omitted=mass%:E ->
  (forall x, omitted x -> NH (Dg x) <= Num.sqrt (m%:R:R) /\ NH (Du x) <= Num.sqrt (m%:R:R)) ->
  (forall x, omitted x -> (op (Hess x) <= 2)%E) ->
  (forall x, omitted x -> forall w, `|dG (Du x) w| <= 2*NH (Du x)*NH w) ->
  @mk2_6_2_T_action R m k U hU U Hess (fun x => Dg x-Du x) S ->
  @mk2_6_2_L_action R m k U hU U dG Du 0 ->
  forall theta : DT, (@mk2_6_6_test_norm R m k U hU 0 +oo theta <= 1)%E ->
  exists a b c : R,
    I good (frozen theta) a /\ I omitted (frozen theta) b /\
    I good (flux theta) (-c) /\ I omitted (flux theta) c /\
    value S theta = -(a+b) /\ `|b| + `|c| <= 6*Num.sqrt (m%:R:R)*mass.
Proof.
move=> dim measured_U measured_E mass_omitted lengths op_bound flux_bound action homogeneous theta unit.
have test := @mk2_6_6_unit_test_gradient R m k U hU theta unit.
have full_frozen := action theta.
rewrite /is_elliptic_energy setIid in full_frozen.
have full_flux := homogeneous theta.
have zero_map : value 0 = 0 := linear0 (hom_as_linear value).
have value_zero : value 0 theta = 0 by rewrite zero_map hom_zeroE.
rewrite setIid value_zero oppr0 in full_flux.
have [a [on_good off_good]] := @split_subset_integral (frozen theta) (-value S theta) measured_U measured_E full_frozen.
have [d [on_good_flux off_good_flux]] := @split_subset_integral (flux theta) 0 measured_U measured_E full_flux.
rewrite sub0r in off_good_flux.
pose b := -value S theta-a.
pose c := -d.
exists a,b,c; split=> //; split=> //; split; first by rewrite /c opprK.
split=> //; split; first by rewrite /b [a+(-value S theta-a)]addrC subrK opprK.
have measured_omitted := measure_measurable_difference measure_Leb measured_U measured_E.
exact: (@mk2_9_19_omitted_base_actions R m k omitted Hess Dg Du (D theta) dG b c mass
  dim measured_omitted mass_omitted (fun x hx => test x hx.1) lengths op_bound flux_bound off_good off_good_flux).
Qed.

End DecayBarycentreBaseSplit.
