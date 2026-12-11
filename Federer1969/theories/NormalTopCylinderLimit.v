(** Federer (1969), 4.5.8, p. 481: the limits j -> oo in the proof of
    4.5.8 for an m-current P on R^{n+1} representable by integration
    whose image p_# ||P|| is a Radon measure over R^n.
    "if mu is any Radon measure over R^{n+1} such that p_# mu is a
    Radon measure, then mu[p^{-1}(K) /\ {y : |y_{n+1}| >= j}] -> 0 as
    j -> oo for every compact K in R^n, because mu[p^{-1}(K)] < oo."
    This file proves the two consequences used in the proof: a
    continuous bounded m-form field Phi on R^{n+1} vanishing off
    p^{-1}(K) has an integral int <P->(x), Phi(x)> d||P|| x; and if
    test forms theta_j have the values c_j(x) Phi(x) with |c_j| <= C
    and c_j(x) = g for all large j, then P(theta_j) tends to g times
    that integral (bounded convergence, 2.4.9).  Supplied proof
    details. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws RealMetricBackground InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates AlternatingForms ExteriorGrading RealFunctionalNormUP
  ContinuousDualUP CurrentCoefficientNorms CurrentCoefficientCompleteness
  CurrentMultivectorDual MultivectorDualUP MultivectorDualSealed
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP DistributionIntegralFieldUP
  WeakEvaluationTopologyUP
  WeakEvaluationMeasurableCoordinates VectorDaniellRationalSpan
  MeasurableVariableDualPairing RealTotalMeasurabilityProjection
  NormBoundedLinearTopology NormFiniteLinearBound MeasureUP
  MeasureFiniteClosure RadonMeasureUP PartialFunctionUP MeasureAlmostBasic
  PartialFunctionBasic PartialFunctionPreimages MeasurableFunctionUP
  ExtendedRealOrderTopology ExtendedRealOrderLimit MeasureIntegralUP
  SummableRealFunctionUP
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureExtendedCharacteristicIntegral SlicePropertiesFlatSummable
  SummableRealArithmetic VectorDaniellPairingMeasurability
  SmoothTestEvaluation DistributionVariationDomain CurrentSliceFlatLength
  NormalTopSlab NormalTopSlabForm NormalTopForms NormalTopStatement
  NormalTopFunctional NormalTopCoefficient NormalTopIntegrable.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopCylinderLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R (n + 1)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C := (@current_space R h2 (n + 1) setT hU m).
Local Notation rep :=
  (@is_integration_representable_current R h2 (n + 1) m setT hU).
Local Notation ed := (@MultivectorDual.evaluation R X m).
Local Notation NY := (@current_form_comass R h2 (n + 1) m).
Local Notation hNY := (@current_form_comass_real_norm R h2 (n + 1) m).
Local Notation hDual := (@current_multivector_continuous_dual R h2 (n + 1) m).
Local Notation DN := (@current_vector_mass R h2 (n + 1) m).
Local Notation hE := (@current_smooth_space_laws R h2 (n + 1) setT hU m).
Local Notation DT := (@current_test_space R h2 (n + 1) setT hU m).
Local Notation dvalues := (@distribution_domain_values R XT setT
  (A_m X R^o m) DT (smooth_test_values_hom hE)).
Local Notation action := (@current_value R h2 (n + 1) setT hU m).
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation ZT := (real_norm_metric_space hNZ).
Local Notation VT := (set_type (setT : set ZT)).
Local Notation cyl := (@normal_top_cylinder R n).

Variables (P : C) (hP : rep P).
Hypothesis hRadon :
  is_radon_measure (normal_top_image (normal_top_variation P)).

Local Notation rho := (@NormalisedCurrent.measure R h2 (n + 1) m setT hU P hP).
Local Notation xi :=
  (@NormalisedCurrent.auxiliary_density R h2 (n + 1) m setT hU P hP).
Local Notation hL := (@NormalisedCurrent.laws R h2 (n + 1) m setT hU P hP).

(** Source for [normal_top_form_cylinder_finite]: "mu[p^{-1}(K)] < oo"
    for mu = ||P|| and compact K in R^n, Federer 4.5.8, p. 481, since
    p_# ||P|| is a Radon measure.  Supplied proof detail. *)
Lemma normal_top_form_cylinder_finite (K : set VT) : compact K ->
  (normal_top_variation P (cyl K) < +oo)%E.
Proof.
move=> hK.
have hKc : compact (set_val @` K : set ZT).
  apply: continuous_compact hK; apply: continuous_subspaceT => x.
  exact: initial_continuous.
exact: (radon_compact_finite hRadon hKc).
Qed.

(** Source for [normal_top_form_cylinder_measurable]: p^{-1}(K) is
    closed, hence ||P|| measurable, Federer 4.5.8, p. 481 (2.2.3, 4.1.7).
    Supplied proof detail. *)
Lemma normal_top_form_cylinder_measurable (K : set VT) : compact K ->
  measure_measurable rho (cyl K).
Proof.
move=> hK.
have hKc : compact (set_val @` K : set ZT).
  apply: continuous_compact hK; apply: continuous_subspaceT => x.
  exact: initial_continuous.
have hBase := normalised_distribution_representation_laws hL.
have hr := distribution_representation_radon hBase.
have hClosed : closed (set_val @` K : set ZT).
  exact: (compact_closed (radon_hausdorff hRadon) hKc).
have hOpen := (continuousP _).1 (@normal_top_lower_continuous R n) _
  (closed_openC hClosed).
have -> : cyl K = ~` ((fun x : UT => (normal_top_projection R n (set_val x)
    : ZT)) @^-1` (~` (set_val @` K))).
  by rewrite preimage_setC setCK.
apply: measure_measurable_complement.
exact: (radon_open_measurable hr hOpen).
Qed.

Variables (Phi : UT -> A_m X R^o m) (K : set VT) (B : R).
Hypothesis hK : compact K.
Hypothesis hPhiC : continuous (Phi : UT -> real_norm_metric_space hNY).
Hypothesis hPhiB : forall x, NY (Phi x) <= B.
Hypothesis hPhi0 : forall x, ~ cyl K x -> Phi x = 0.

(** Source for [normal_top_form_dominated]: the measurability of
    <P->, Phi> and its bound by B 1_{p^{-1}(K)}, which is ||P||
    summable since ||P|| p^{-1}(K) < oo, Federer 4.5.8, p. 481.
    Supplied proof detail. *)
Lemma normal_top_form_dominated :
  [/\ is_measure_measurable_function rho
      (real_total_integrand (fun x => ed (xi x) (Phi x))),
    is_measure_integral rho (real_total_integrand (fun x =>
      B * @CharacteristicFunction.value R UT (cyl K) x))
      (B * fine (rho (cyl K)))%:E &
    forall x, `|ed (xi x) (Phi x)| <=
      B * @CharacteristicFunction.value R UT (cyl K) x].
Proof.
have hfin := normal_top_form_cylinder_finite hK.
rewrite (normal_top_variation_represented hP) in hfin.
have hS := normal_top_form_cylinder_measurable hK.
have hBase := normalised_distribution_representation_laws hL.
have hm := distribution_representation_measure hBase.
have hr := distribution_representation_radon hBase.
pose s := @CharacteristicFunction.value R UT (cyl K).
have hs := @CharacteristicFunction.laws R UT (cyl K).
have hfn : rho (cyl K) \is a fin_num.
  by rewrite ge0_fin_numE ?(measure_nonnegative hm).
have hW := distribution_representation_weak_measurable hBase.
have hXi := @weak_evaluation_measurable_coordinates _ _ _ _ _ _ _ _ hm _ hW.
have hDN := real_total_measurability_projection hm
  (normalised_distribution_density_norm_measurable hL).
have [F hF] := rational_dense_subspace_exists
  (@current_form_separable R h2 (n + 1) m).
pose k x : Hom (A_m X R^o m) R^o := ed (xi x).
have hk x y : `|k x y| <= DN (xi x) * NY y.
  exact: (real_functional_norm_bound (continuous_dual_norm_laws hDual (xi x))
    y).
have hC x : 0 <= DN (xi x).
  exact: (real_functional_norm_nonnegative
    (continuous_dual_norm_laws hDual (xi x))).
have hPhi : is_measure_measurable_function rho
    (partial_function_total (Phi : UT -> real_norm_metric_space hNY)).
  constructor.
  - rewrite partial_function_total_domain.
    exact: measure_almost_everywhere_true hm.
  - move=> V hV; rewrite partial_function_total_preimage.
    exact: (radon_open_measurable hr ((continuousP _).1 hPhiC V hV)).
split.
- exact: (@measurable_variable_dual_pairing R UT (A_m X R^o m) NY hNY F
    hF rho hm k (fun x => DN (xi x)) hC hk hDN Phi (fun y _ => hXi y) hPhi).
- apply: real_total_integral_scale; first exact: hm.
  rewrite slice_real_total_integrandE fineK //.
  exact: (measure_total_characteristic_integral hm hs hS).
- move=> x; case: (pselect (cyl K x)) => hx.
  + rewrite (characteristic_on_set hs hx) mulr1.
    apply: le_trans (hk x (Phi x)) _.
    have h1 := normalised_distribution_density_unit_bound hL x.
    apply: le_trans (ler_wpM2r _ h1) _; last by rewrite mul1r.
    exact: (real_seminorm_nonnegative hNY.1).
  + rewrite (characteristic_off_set hs hx) mulr0 (hPhi0 hx).
    by rewrite linear0 normr0.
Qed.

(** Source for [normal_top_form_integral]: the integral
    int <P->(x), Phi(x)> d||P|| x exists, Federer 4.5.8, p. 481 (the
    value [P](Phi) of P at a form not of compact support, read through
    the integral representation of 4.1.7, p. 358).  Supplied proof
    detail, with the bound |a| <= B ||P|| p^{-1}(K). *)
Lemma normal_top_form_integral : exists a : R,
  is_measure_integral (normal_top_variation P)
    (real_total_integrand (fun x => ed (normal_top_density P x) (Phi x)))
    a%:E /\ `|a| <= B * fine (normal_top_variation P (cyl K)).
Proof.
rewrite (normal_top_variation_represented hP).
rewrite (normal_top_density_represented hP).
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws hL).
have [hFm hG hb] := normal_top_form_dominated.
have [c [hc hcB]] := real_total_dominated_integral hm hFm hG hb.
by exists c.
Qed.

(** Source for [normal_top_eventual_limit]: an eventually constant
    sequence of reals converges to its final value (2.1.1, p. 51), used
    for c_j(x) in the limits j -> oo of Federer 4.5.8, pp. 481-482.
    Supporting lemma. *)
Lemma normal_top_eventual_limit (u : nat -> R) (l : R) :
  (exists N, forall j, (N <= j)%N -> u j = l) ->
  extended_order_limit (fun j => (u j)%:E) l%:E.
Proof.
move=> [N hN]; split=> [b hb|b hb]; exists N => j hj; by rewrite hN.
Qed.

(** Source for [normal_top_cutoff_limit]: if theta_j are test m-forms
    with theta_j(x) = c_j(x) Phi(x), |c_j| <= C and c_j(x) = g for
    all large j, then P(theta_j) -> g int <P->, Phi> d||P|| as
    j -> oo, Federer 4.5.8, pp. 481-482 (the limits T = lim T_j and
    dT = lim dT_j, by bounded convergence 2.4.9 with the summable
    bound C B 1_{p^{-1}(K)}).  Supplied proof detail. *)
Lemma normal_top_cutoff_limit (theta : nat -> DT) (c : nat -> UT -> R)
    (C0 g a : R) :
  0 <= C0 -> (forall j x, dvalues (theta j) x = c j x *: Phi x) ->
  (forall j x, `|c j x| <= C0) ->
  (forall x, exists N, forall j, (N <= j)%N -> c j x = g) ->
  is_measure_integral (normal_top_variation P)
    (real_total_integrand (fun x => ed (normal_top_density P x) (Phi x)))
    a%:E ->
  extended_order_limit (fun j => (action P (theta j))%:E) (g * a)%:E.
Proof.
move=> hC0 hth hc hlim.
rewrite (normal_top_variation_represented hP).
rewrite (normal_top_density_represented hP) => ha.
have hBase := normalised_distribution_representation_laws hL.
have hm := distribution_representation_measure hBase.
have [_ hG hb] := normal_top_form_dominated.
pose s := @CharacteristicFunction.value R UT (cyl K).
apply: (@real_pointwise_dominated_known_integral_limit R UT rho hm
  (fun j x => ed (xi x) (dvalues (theta j) x))
  (fun x => g * ed (xi x) (Phi x)) (fun x => C0 * (B * s x))).
- have hH := real_total_integral_scale hm C0 hG.
  by exists (C0 * (B * fine (rho (cyl K)))).
- by move=> j; exact: (distribution_representation_action hBase (theta j)).
- have hT := real_total_integral_scale hm g ha; exact: hT.
- move=> j x; rewrite hth linearZ normrM.
  exact: ler_pM (normr_ge0 _) (normr_ge0 _) (hc j x) (hb x).
- move=> x; apply: normal_top_eventual_limit.
  have [N hN] := hlim x; exists N => j hj.
  by rewrite hth linearZ hN.
Qed.

End NormalTopCylinderLimit.
