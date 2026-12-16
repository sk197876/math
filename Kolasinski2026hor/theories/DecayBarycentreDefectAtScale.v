(** Kolasiński, Lemma 9.19, equation (LGg-final).
    Combine the two actual barycentre actions with the integrated
    good-fibre identity. Use the square integral of the barycentre
    gradient error and the corresponding sheet square integrals. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom Bilinear InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP
  CurrentMapDifferential SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticEnergyComparison
  EuclideanLebesgueDimensions Distributions MeasureUP MeasureSubsetIntegral SummableRealFunctionUP
  NumericalSum NonnegativeSum.
From MK2 Require Import Ellipticity EllipticOperators NegativeNorms DecayBarycentreBaseSplit DecayBarycentreCoefficientBounds
  DecayHessianRemainderIntegral DecayEquationDefectTest DecayEquationDefectScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayBarycentreDefectAtScale.
Variables (R : realType) (m k Q : nat) (J : choiceType).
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
Local Notation Lap := (@mk2_6_5_laplacian_form R m k).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variables (U E : set T) (hU : forall x, U x -> norm_domain_interior NX U x).
Local Notation good := (U `&` E).
Local Notation omitted := (U `\` E).
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation value := (@distribution_value R X Y NX NY GX GY U hU).
Local Notation D theta := (@current_map_differential R m k U (tv theta)).
Local Notation I W f t := (is_measure_subset_integral Leb W (real_total_integrand f) t%:E).
Local Notation test_norm := (@mk2_6_6_test_norm R m k U hU 0 +oo).
Local Notation neg_norm := (@mk2_6_6_negative_norm R m k U hU 0 +oo).
Local Notation T_act := (@mk2_6_2_T_action R m k U hU U).
Local Notation L_act := (@mk2_6_2_L_action R m k U hU U).
Variables (dG : H -> Hom H R^o) (Hess : H -> A) (B : X -> A) (Dg Du : X -> H).
Variables (S S_rem S_frozen : DD) (s xi C1 C2 L eps mass energy total : R) (e : J -> R).
Local Notation Diff := (fun x : X => Dg x-Du x).
Local Notation F := (fun x : X => Hess (Du x)).
Local Notation frozen theta := (fun x : X => elliptic_form_value (F x) (D theta x) (Diff x)).
Local Notation flux theta := (fun x : X => dG (Du x) (D theta x)).
Local Notation size := (s^+m*xi^+2).
Local Notation q := (Q%:R : R).

Theorem mk2_9_19_barycentre_defect_of_good_base_identity :
  (0 < m)%N -> (0 < Q)%N -> 0 < s -> 0 <= C1 -> 0 <= C2 -> 0 <= L ->
  measure_measurable Leb U -> measure_measurable Leb E -> Leb omitted=mass%:E -> mass <= C1*size ->
  (forall x, omitted x -> NH (Dg x) <= Num.sqrt (m%:R:R) /\ NH (Du x) <= Num.sqrt (m%:R:R)) ->
  0 <= eps < 1 -> dG 0 = 0 ->
  (forall z, (op (Hess z-Lap)%R <= eps%:E)%E) ->
  (forall z z', (op (Hess z-Hess z')%R <= (L*NH (z-z'))%:E)%E) ->
  (forall t, exists D : H -> Hom H R^o,
    (forall z, has_norm_differential NH (fun y : R^o => `|y|) setT (fun q' => dG q' t) z (D z)) /\
    forall z v, D z v=elliptic_form_value (Hess z) v t) ->
  (forall x, U x -> (op (B x) <= (L/2*NH (Diff x))%:E)%E) ->
  S=S_rem+S_frozen -> T_act B Diff S_rem -> T_act F Diff S_frozen -> L_act dG Du 0 ->
  is_elliptic_gradient_square U Diff energy ->
  (forall j, 0 <= e j) -> nonnegative_sum setT (fun j => (e j)%:E)=total%:E -> energy+total <= C2*size ->
  (forall theta : DT, (test_norm theta <= 1)%E -> forall a c,
    I good (frozen theta) a -> I good (flux theta) (-c) ->
    exists (r : J -> R) (P V : R),
      (forall j, `|r j| <= (L/2)*e j) /\ numerical_sum setT (fun j => (r j)%:E)=Some P%:E /\
      q*a = P+V+q*c /\ `|V| <= m%:R*C1*size) ->
  ((s^-m)%:E * neg_norm S <= ((C2*L+7 * m%:R*C1)*xi^+2)%:E)%E.
Proof.
move=> dim Q0 s0 C10 C20 L0 measured_U measured_E mass_omitted bound_mass lengths eps_range zero close lip derivative
  bound_rem actions rem_act frozen_act hom_act square e0 e_sum e_bound good_fibres.
have [Hess_cap flux_cap] := @mk2_9_19_barycentre_coefficient_bounds R m k dG Hess eps L eps_range L0 zero close lip derivative.
apply: (@mk2_9_19_scaled_equation_defect R m k U hU S s xi C1 C2 L dim s0 C10 C20 L0)=> theta unit.
have [a [b [c [on_good [off_good [on_flux [off_flux [frozen_value off_bound]]]]]]]] :=
  @mk2_9_19_barycentre_base_split R m k U E hU dG F Dg Du S_frozen mass dim measured_U measured_E mass_omitted
    lengths (fun x _ => Hess_cap (Du x)) (fun x _ => flux_cap (Du x)) frozen_act hom_act theta unit.
have [r [P [V [r_bound [r_sum [identity V_bound]]]]]] := good_fibres theta unit a c on_good on_flux.
have test := @mk2_6_6_unit_test_gradient R m k U hU theta unit.
have rem_test := rem_act theta; rewrite setIid in rem_test.
have estimate := @mk2_9_19_remainder_test_integral R m k U B Diff (D theta) L (-value S_rem theta) energy
  L0 test bound_rem square rem_test.
rewrite normrN in estimate.
have q_neq : q != 0 by rewrite pnatr_eq0 -lt0n.
have expand : a = q^-1*(P+V)+c.
  have h := congr1 (fun t : R => q^-1*t) identity.
  have /= := h.
  by rewrite [q^-1*(q*a)]mulrA mulrDr [q^-1*(q*c)]mulrA (mulVf q_neq) !mul1r.
have add_value : value (S_rem+S_frozen) theta = value S_rem theta+value S_frozen theta.
  by rewrite (linD (hom_linear value)) hom_addE.
have eq_test : -value S theta = -value S_rem theta+b+c+q^-1*(P+V).
  by rewrite actions add_value frozen_value expand; ring.
have total_bound := @mk2_9_19_equation_defect_test_bound R J Q r e (-value S theta) (-value S_rem theta)
  P b c energy L total V Q0 L0 e0 r_bound e_sum r_sum eq_test (ltac:(by rewrite normrN)).
rewrite normrN in total_bound.
have first := @ler_wpM2l R (L/2) (divr_ge0 L0 (ler0n R 2)) _ _ e_bound.
have rest := @ler_wpM2l R (6*Num.sqrt (m%:R:R)) (mulr_ge0 (ler0n R 6) (sqrtr_ge0 _)) _ _ bound_mass.
apply: le_trans total_bound _.
have h := lerD (lerD first (le_trans off_bound rest)) V_bound.
have regroup : L/2*(C2*size)+6*Num.sqrt (m%:R:R)*(C1*size)+m%:R*C1*size =
    (L/2*C2+6*Num.sqrt (m%:R:R)*C1+m%:R*C1)*size by ring.
by rewrite regroup in h.
Qed.

End DecayBarycentreDefectAtScale.
