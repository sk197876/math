(** Kolasiński, Lemma 9.19, equation (LGg-final).
    Obtain the scaled defect from the actual barycentre and sheet
    gradients, the two squared gradient integrals, and the sum of
    the actual sheet fluxes on unit tests. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts Hom
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP CurrentMapDifferential
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EuclideanLebesgueDimensions Distributions
  MeasureUP MeasureFiniteClosure MeasureRestriction MeasureAlmostUP MeasureSubsetIntegral MeasurableFunctionUP
  RestrictedFunctionMeasurability PartialFunctionBasic SummableRealFunctionUP NumericalSum NonnegativeSum.
From MK2 Require Import EllipticOperators Ellipticity NegativeNorms EnergyHessianMeasuredFields EnergyTestGradient
  DecayBarycentreCoefficientBounds DecayBarycentreLinearisation DecayBarycentreGradientLone
  DecayBarycentreDefectAtScale DecayGoodFibreDefect.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayDefectFromSheets.
Variables (R : realType) (m k Q : nat) (J : countType).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation B := (S_m H R^o 2).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R k).
Local Notation HP := (@euclidean_hom_inner_productP R m k).
Local Notation T := (inner_metric_space IP).
Local Notation W := (inner_metric_space HP).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation NH := (inner_norm HP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GY := (inner_norm_real_norm JP).
Local Notation GH := (inner_norm_real_norm HP).
Local Notation op := (@symmetric_operator_norm R H R^o NH GH.1 (fun z : R^o => `|z|) 2).
Local Notation Lap := (@mk2_6_5_laplacian_form R m k).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Variables (U E : set T) (hU : forall x, U x -> norm_domain_interior NX U x).
Local Notation good := (U `&` E).
Local Notation omitted := (U `\` E).
Local Notation mu := (measure_restrict Leb U).
Local Notation measure_mu := (measure_restrict_is_measure measure_Leb U).
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation D theta := (@current_map_differential R m k U (tv theta)).
Local Notation test_norm := (@mk2_6_6_test_norm R m k U hU 0 +oo).
Local Notation neg_norm := (@mk2_6_6_negative_norm R m k U hU 0 +oo).
Local Notation L_act := (@mk2_6_2_L_action R m k U hU U).
Variables (dG : H -> Hom H R^o) (Hess : H -> B) (Dg Du : T -> W) (Df : J -> T -> W) (A : J -> set T).
Variables (S : DD) (s xi C1 C2 L eps volume_U volume_G mass energy total : R) (e : J -> R).
Local Notation q := (Q%:R : R).
Local Notation scale := (s^+m*xi^+2).
Local Notation cap := (Num.sqrt (m%:R:R)).
Local Notation field V F := (is_measure_measurable_function (measure_restrict Leb V) (partial_function_total F)).
Local Notation flux theta j := (real_total_integrand (fun x : T => dG (Df j x) (D theta x))).

Theorem mk2_9_19_scaled_defect_from_sheet_gradients :
  (0 < m)%N -> (0 < Q)%N -> 0 < s -> 0 <= C1 -> 0 <= C2 -> 0 <= L ->
  measure_measurable Leb U -> measure_measurable Leb E -> mu setT=volume_U%:E -> Leb good=volume_G%:E ->
  Leb omitted=mass%:E -> mass <= C1*scale -> (forall j, measure_measurable Leb (A j) /\ A j `<=` good) ->
  (forall x, U x -> NH (Dg x) <= cap /\ NH (Du x) <= cap) -> (forall j x, A j x -> NH (Df j x) <= cap) ->
  0 <= eps < 1 -> dG 0=0 -> (forall z, (op (Hess z-Lap)%R <= eps%:E)%E) ->
  (forall z z', (op (Hess z-Hess z')%R <= (L*NH (z-z'))%:E)%E) ->
  (forall t, exists D : H -> Hom H R^o,
    (forall z, has_norm_differential NH (fun y : R^o => `|y|) setT (fun z' => dG z' t) z (D z)) /\
    forall z w, D z w=elliptic_form_value (Hess z) w t) ->
  field U Dg -> field U Du -> (forall j, field (A j) (Df j)) -> L_act dG Dg S -> L_act dG Du 0 ->
  measure_almost_everywhere_on Leb good [set x | exists enum : 'I_Q -> J,
    injective enum /\ [set j | A j x] = enum @` setT /\ Dg x = q^-1 *: (\sum_i Df (enum i) x)] ->
  is_elliptic_gradient_square U (fun x => Dg x-Du x) energy ->
  (forall j, is_elliptic_gradient_square (A j) (fun x => Df j x-Du x) (e j)) ->
  (forall j, 0 <= e j) -> nonnegative_sum setT (fun j => (e j)%:E)=total%:E -> energy+total <= C2*scale ->
  (forall theta : DT, (test_norm theta <= 1)%E ->
    exists (v : J -> R) (V : R),
      (forall j, is_measure_subset_integral Leb (A j) (flux theta j) (v j)%:E) /\
      numerical_sum setT (fun j => (v j)%:E)=Some V%:E /\ `|V| <= m%:R*C1*scale) ->
  ((s^-m)%:E * neg_norm S <= ((C2*L+7 * m%:R*C1)*xi^+2)%:E)%E.
Proof.
move=> dim Q0 s0 C10 C20 L0 measured_U measured_E mass_U mass_G mass_off bound_off
  support slopes sheet_slopes eps_range zero close lip derivative measured_g measured_u measured_f action_g homogeneous
  mean square sheet_squares e0 e_sum e_bound flux_sums.
have [Hess_cap flux_cap] := @mk2_9_19_barycentre_coefficient_bounds R m k dG Hess eps L eps_range L0 zero close lip derivative.
have measurable_diff := @mk2_6_16_measurable_hom_subtract R m k T mu measure_mu Dg Du measured_g measured_u.
have L1 := @mk2_9_19_gradient_lone_of_square R m k U (fun x => (Dg x-Du x : W)) volume_U energy
  measured_U mass_U measurable_diff square.
have [avg [S_rem [S_frozen [_ [_ [remainder_cap [remainder_action [frozen_action linearised]]]]]]]] :=
  @mk2_9_19_barycentre_linearisation R m k U hU dG Hess Dg Du 2 L S measured_U (ler0n R 2) L0
    Hess_cap lip derivative measured_g measured_u L1 action_g homogeneous.
apply: (@mk2_9_19_barycentre_defect_of_good_base_identity R m k Q J U E hU dG Hess
  (fun x => avg (Du x,Dg x-Du x)-Hess (Du x)) Dg Du S S_rem S_frozen s xi C1 C2 L eps mass energy total e
  dim Q0 s0 C10 C20 L0 measured_U measured_E mass_off bound_off _ eps_range zero close lip derivative
  (fun x _ => remainder_cap x) linearised remainder_action frozen_action homogeneous square e0 e_sum e_bound).
- by move=> x Ux; exact: slopes x Ux.1.
move=> theta unit a c frozen_value hom_value.
have measured_G := @measure_measurable_intersection R T Leb measure_Leb U E measured_U measured_E.
have [v [V [integrals_v [sum_v bound_v]]]] := flux_sums theta unit.
have Z_unit := @mk2_6_6_unit_test_gradient R m k U hU theta unit.
have for_sheet j (F : T -> W) : field U F -> field (A j) F.
  move=> measured_F.
  have restricted := @measurable_function_for_restricted_measure R T W mu measure_mu (A j) _ measured_F.
  have equal : measure_restrict mu (A j)=measure_restrict Leb (A j).
    apply: funext=> K; rewrite /measure_restrict setIA.
    have meet : U `&` A j=A j.
      apply/seteqP; split=> x; first by move=> [].
      move=> Ax; split=> //; exact: ((support j).2 x Ax).1.
    by rewrite meet.
  by rewrite equal in restricted.
have Z_meas := (@mk2_6_16_smooth_test_gradient_l2 R m k U hU theta).1.
have all_measured j : field (A j) (Df j) /\ field (A j) Du /\ field (A j) (fun x => (D theta x : W)).
  by split; first exact: measured_f; split; apply: for_sheet.
have all_slopes j x : A j x -> NH (D theta x) <= 1 /\ NH (Du x) <= cap /\ NH (Df j x) <= cap.
  move=> Ax; have Ux := ((support j).2 x Ax).1.
  by split; first exact: Z_unit; split; [exact: (slopes x Ux).2|exact: sheet_slopes].
have [r [P [remainders [sum_r identity]]]] :=
  @mk2_9_19_good_base_defect_from_sheet_data R m k Q J good A Dg Du (fun x => (D theta x : W)) Df dG Hess e v L total
    a c V volume_G cap Q0 (sqrtr_ge0 _) L0 measured_G mass_G support Hess_cap flux_cap lip derivative all_slopes
    frozen_value hom_value mean all_measured sheet_squares e0 e_sum integrals_v sum_v.
by exists r,P,V; split; [move=> j; exact: (remainders j).2|].
Qed.

End DecayDefectFromSheets.
