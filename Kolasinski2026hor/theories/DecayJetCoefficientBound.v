(** Kolasiński, Lemma 10.5, the first Hölder estimate on the
    averaged coefficient. Estimate the difference of the
    segment integrals in the symmetric operator norm. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP RealMetricBackground
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms WhitneyFormBridge
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralComparison MeasureIntegralAbsolute
  MeasureSubsetIntegral RestrictedIntegralIdentity LebesgueScalarMeasure LebesgueCharacteristicQuotients
  FiniteMeasureBoundedNorm SummableRealFunctionUP SummableRealArithmetic VectorDaniellPairingMeasurability
  MeasureAlmostUP MeasureAlmostBasic MeasureRestrictionSupport AdmissibleDeformationRectifiableRestriction
  PartialExtendedOrderLoci PartialAbsolutePartsGraph
  RealPowerHalfNatural RealPower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetCoefficientBound.
Variables (R : realType) (m k : nat) (X : Type).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation A := (S_m H R^o 2).
Local Notation HP := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm HP).
Local Notation hN := (inner_norm_real_norm HP).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation op := (@symmetric_operator_norm R H R^o N hN.1 NS 2).
Local Notation T := (real_line_metric R).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation measure_Leb := (@lebesgue_scalar_is_measure R).
Local Notation I := ([set t : T | (t : R) \in `[0,1]]).
Local Notation mu := (measure_restrict Leb I).
Local Notation measure_mu := (measure_restrict_is_measure measure_Leb I).
Variables (Hess : H -> A) (B : X -> A) (F G : X -> H) (C : R).
Local Notation segment x t := (G x+t*:(F x-G x)).

Theorem mk2_10_5_averaged_hessian_difference_on (D : set H) :
  0 <= C ->
  (forall z z', D z -> D z' -> (op (Hess z-Hess z')%R <= (C*N (z-z'))%:E)%E) ->
  (forall x u v, is_measure_subset_integral Leb I (real_total_integrand
    (fun t => elliptic_form_value (Hess (segment x t)) u v)) (elliptic_form_value (B x) u v)%:E) ->
  forall x y, (forall t, I t -> D (segment x t) /\ D (segment y t)) ->
    (op (B x-B y)%R <= (C*(N (F x-F y)+2*N (G x-G y)))%:E)%E.
Proof.
move=> C0 lip integral x y contains.
pose cap := C*(N (F x-F y)+2*N (G x-G y)).
have point t : I t -> (op (Hess (segment x t)-Hess (segment y t))%R <= cap%:E)%E.
  move=> tI; apply: le_trans (lip _ _ (contains t tI).1 (contains t tI).2) _.
  rewrite lee_fin /cap; apply: (@ler_wpM2l R C C0).
  have identity : segment x t-segment y t = (G x-G y)+t*:((F x-F y)-(G x-G y)).
    have rearrange : (F x-G x)-(F y-G y) = (F x-F y)-(G x-G y).
      by rewrite !opprB [G y-F y]addrC [G y-G x]addrC addrACA.
    by rewrite opprD addrACA -scalerBr rearrange.
  move: tI; rewrite /I in_itv /= => /andP[t0 t1].
  rewrite identity; apply: le_trans (inner_norm_triangle HP _ _) _.
  rewrite inner_normZ (ger0_norm t0).
  have tri := inner_norm_triangle HP (F x-F y) (-(G x-G y)).
  rewrite inner_normN in tri.
  have h := lerD (lexx (N (G x-G y))) (ler_pM t0 (inner_norm_nonnegative HP _) t1 tri).
  have regroup : N (G x-G y)+(N (F x-F y)+N (G x-G y)) = N (F x-F y)+2*N (G x-G y) by ring.
  by rewrite mul1r regroup in h.
apply/symmetric_operator_norm_bound=> slot unit_slot.
have [u [v tupleE]] : exists u v : H, slot = [tuple u;v].
  clear unit_slot.
  case/tupleP: slot=> u t; case/tupleP: t=> v t.
  by exists u,v; rewrite (tuple0 t).
have measured_I : measure_measurable Leb I := @lebesgue_closed_test_interval_measurable R 0 1.
have mass : mu setT = (1:R)%:E by rewrite /measure_restrict setIT lebesgue_scalar_segment ?ler01 ?subr0.
have Cint := @finite_measure_constant_integral R T mu measure_mu 1 cap mass.
rewrite mulr1 in Cint.
have Icap : is_measure_integral mu (real_total_integrand (fun _ : T => cap)) cap%:E.
  by apply: (measure_integral_graph_equivalent _ Cint)=> t z; rewrite real_total_integrand_graph.
have restriction f b := @restricted_integral_zero_extension_iff R T Leb measure_Leb I
  (real_total_integrand f) b%:E measured_I.
have ix := (restriction _ _).2 (integral x u v).
have iy := (restriction _ _).2 (integral y u v).
have diff := @real_total_integral_subtract R T mu measure_mu _ _ _ _ ix iy.
have inside := @measure_restrict_almost_everywhere_set R T Leb measure_Leb I.
have dominated : measure_almost_everywhere mu
    [set t | `|elliptic_form_value (Hess (segment x t)) u v-elliptic_form_value (Hess (segment y t)) u v| <= cap].
  apply: (@measure_almost_everywhere_mono R T mu measure_mu _ _ _ inside)=> t tI.
  have h := le_trans
    (symmetric_operator_norm_upper hN.1 NS (Hess (segment x t)-Hess (segment y t))%R unit_slot)
    (point t tI).
  by move: h; rewrite tupleE sform_subE lee_fin /elliptic_form_value.
have [b [ib hb]] := measure_integral_absolute_bound measure_mu diff.
have order : measure_almost_everywhere mu (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand (fun t =>
      elliptic_form_value (Hess (segment x t)) u v-elliptic_form_value (Hess (segment y t)) u v)))
    (real_total_integrand (fun _ : T => cap))).
  apply: (@measure_almost_everywhere_mono R T mu measure_mu _ _ _ dominated)=> t ht.
  exists (`|elliptic_form_value (Hess (segment x t)) u v-elliptic_form_value (Hess (segment y t)) u v|)%:E, cap%:E.
  split.
  - exists (elliptic_form_value (Hess (segment x t)) u v-elliptic_form_value (Hess (segment y t)) u v)%:E.
    by rewrite real_total_integrand_graph abse_EFin.
  by rewrite real_total_integrand_graph lee_fin.
have h := le_trans hb (measure_integral_monotone measure_mu ib Icap order).
rewrite abse_EFin lee_fin in h.
by rewrite tupleE sform_subE -/(elliptic_form_value _ u v).
Qed.

Theorem mk2_10_5_averaged_hessian_difference :
  0 <= C ->
  (forall z z', N z <= 1 -> N z' <= 1 -> (op (Hess z-Hess z')%R <= (C*N (z-z'))%:E)%E) ->
  (forall x u v, is_measure_subset_integral Leb I (real_total_integrand
    (fun t => elliptic_form_value (Hess (segment x t)) u v)) (elliptic_form_value (B x) u v)%:E) ->
  forall x y, N (F x) <= 1 -> N (F y) <= 1 -> N (G x) <= 1 -> N (G y) <= 1 ->
    (op (B x-B y)%R <= (C*(N (F x-F y)+2*N (G x-G y)))%:E)%E.
Proof.
move=> C0 lip integral x y Fx Fy Gx Gy.
have on_segment f g t : N f <= 1 -> N g <= 1 -> I t -> N (g+t*:(f-g)) <= 1.
  move=> f1 g1; rewrite /I in_itv /= => /andP[t0 t1].
  have inv0 : 0 <= 1-t by rewrite subr_ge0.
  have identity : g+t*:(f-g) = t*:f+(1-t)*:g.
    by rewrite scalerBr scalerBl scale1r addrCA.
  rewrite identity; apply: le_trans (inner_norm_triangle HP _ _) _.
  rewrite !inner_normZ (ger0_norm t0) (ger0_norm inv0).
  have h := lerD (@ler_wpM2l R t t0 _ _ f1) (@ler_wpM2l R (1-t) inv0 _ _ g1).
  by rewrite !mulr1 addrCA subrr addr0 in h.
apply: (@mk2_10_5_averaged_hessian_difference_on [set z | N z <= 1] C0 lip integral x y).
by move=> t inside; split; apply: on_segment.
Qed.

End DecayJetCoefficientBound.

(** In the smallness estimate of 10.5 each gradient is
    Lipschitz on the ball of radius 2s with constant at most
    Lambda/(32s). The diameter of that ball is at most 4s. *)
Lemma mk2_10_5_scaled_holder_of_lipschitz (R : realType) (s Lambda d value : R) :
  0 < s -> 0 <= Lambda -> 0 <= d <= 4*s ->
  value <= (Lambda/(32*s))*d ->
  real_power (2*s) (1/2)*value <= (Lambda/8)*real_power d (1/2).
Proof.
move=> s0 Lambda0 /andP[d0 d_cap] h_value.
have power_sqrt (x : R) : 0 <= x -> real_power x (1/2) = Num.sqrt x.
  move=> x0; case: (eqVneq x 0)=> [->|x_ne].
  - by rewrite real_power_zero_base ?sqrtr0 // divf_neq0 ?oner_eq0 ?pnatr_eq0.
  have x_pos : 0 < x by rewrite lt_def x_ne x0.
  exact: real_power_positive_square_root x_pos.
have s2_0 : 0 <= 2*s by rewrite mulr_ge0 ?ler0n ?ltW.
have s4_0 : 0 <= 4*s by rewrite mulr_ge0 ?ler0n ?ltW.
have sd : Num.sqrt d <= Num.sqrt (4*s) by rewrite ler_sqrt.
have s2 : Num.sqrt (2*s) <= Num.sqrt (4*s).
  by rewrite ler_sqrt // ler_pM2r ?ler_nat.
have mul_bound := ler_pM (sqrtr_ge0 (2*s)) (sqrtr_ge0 d) s2 sd.
have cap : Num.sqrt (2*s)*Num.sqrt d <= 4*s by rewrite -expr2 sqr_sqrtr // in mul_bound.
have positive : 0 < 32*s by rewrite mulr_gt0 ?ltr0n.
have factor0 : 0 <= Lambda/(32*s) := divr_ge0 Lambda0 (ltW positive).
have scaled := @ler_wpM2l R (Lambda/(32*s)) factor0 _ _ cap.
have identity : Lambda/(32*s)*(4*s) = Lambda/8.
  rewrite invfM; field; by rewrite gt_eqF ?pnatr_eq0.
rewrite identity in scaled.
rewrite !power_sqrt //.
apply: le_trans (@ler_wpM2l R _ (sqrtr_ge0 (2*s)) _ _ h_value) _.
have value_square : d = Num.sqrt d*Num.sqrt d by rewrite -expr2 sqr_sqrtr.
have regroup : Num.sqrt (2*s)*((Lambda/(32*s))*d) =
    ((Lambda/(32*s))*(Num.sqrt (2*s)*Num.sqrt d))*Num.sqrt d.
  rewrite {1}value_square; ring.
rewrite regroup.
exact: (@ler_wpM2r R _ (sqrtr_ge0 d) _ _ scaled).
Qed.
