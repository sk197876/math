(** Federer (1969), 4.5.9, p. 487. A fixed translation of a
    top-dimensional current acts through its boundary and the
    transgression of 4.1.9, p. 363. Both the test comass and
    its support are controlled before taking a variation bound. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Bilinear Hom TensorUP GrassmannAbbreviations
  EuclideanInnerProduct EuclideanAdditiveGroup RealNormUP NormMetric
  NormOpenDomainLaws InnerNorm HilbertFormCompactness ExteriorGrading
  ExteriorPowers
  ExteriorHomogeneousProducts AlternatingForms AlternatingPairing
  CurrentCoefficientNorms CurrentDualNorm CurrentCovectorDual PairingLinear
  RealFunctionalNormUP CurrentExteriorProductMass
  CurrentExteriorOperatorMassBound
  CurrentSpaces CurrentEqualDomainSmooth SmoothTestSpaces SmoothFunctionSpaceUP
  SmoothTestCompactRepresentation SmoothCompactSet VectorSetSum
  EuclideanClosedSupportTube EuclideanClosedSupportTubeNorm
  CurrentHomotopyUP CurrentHomotopyDomain CurrentHomotopyTransgressionSealed
  CurrentTranslationHomotopy CurrentTranslationChainTestAction
  CurrentTranslationChain CurrentTranslationChainHomotopy CurrentTranslations
  CurrentAboveDimension CurrentBoundary CurrentPointEvaluation
  RealMetricBackground LebesgueScalarMeasure EuclideanLebesgueBoxes
  MeasureSubsetIntegral MeasureIntegralUniqueness SummableRealFunctionUP
  RealSubsetIntegralAgreement RealSubsetIntegralGraph MeasureIntegralUP
  LatticeL1ApproximationLaws FiniteSubsetRealAlmostBounds MeasureAlmostUP
  MeasureAlmostBasic MeasureUP MeasurePushforward
  PushforwardMeasurabilityTransfer RadonBorelRegularity
  CurrentAmbientVariation CurrentDomain CurrentIntegrationCriterion
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP DistributionIntegralFieldUP
  MultivectorDualSealed SummableRealArithmetic
  RealTotalCharacteristicBounds SubgraphSmoothingLocalEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphCoreTranslationTrace.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable m : nat.
Local Notation n := m.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation cv d := (@current_value R h2 n Full hFull d).
Local Notation bd := (@current_boundary R h2 n m Full hFull).
Local Notation E d := (@current_smooth_space R h2 n Full hFull d).
Local Notation DT d := (@current_test_space R h2 n Full hFull d).
Local Notation tv d := (@current_test_value R h2 n Full hFull d).
Local Notation hE d := (@current_smooth_space_laws R h2 n Full hFull d).
Local Notation Inc d := (smooth_test_inclusion (hE d)).
Local Notation V := (exterior_power X m).
Local Notation cm d := (@current_form_comass R h2 n d).
Local Notation hCM d := (@current_form_comass_real_norm R h2 n d).
Local Notation vm d := (@current_vector_mass R h2 n d).
Local Notation hVM d := (@current_vector_mass_real_norm R h2 n d).
Local Notation wedge z eta := (exterior_product
  (exterior_first_inclusion X z) eta).
Local Notation tau z := (@euclidean_translation R n z%R).
Local Notation H z := (@current_translation_homotopy R n z).
Local Notation hH z := (@current_translation_homotopy_laws R n z).
Local Notation hSrc z := (@current_homotopy_source_open R n n
  (fun _ => True) Full Full (fun x : X => x) (tau z) (H z) (hH z).1).
Local Notation hTgt z := (@current_homotopy_target_open R n n
  (fun _ => True) Full Full (fun x : X => x) (tau z) (H z) (hH z).1).
Local Notation omegaZ z omega := (@current_smooth_equal_domain R h2 n
  (1 + m)%N Full Full hFull (hTgt z) (erefl _) (Inc (1 + m)%N omega)).
Local Notation transg z := (@CurrentHomotopyTransgression.value R h2 n n m
  (fun _ => True) Full Full (fun x : X => x) (tau z) (H z) (hH z)).
Local Notation transgValue z omega x := (@current_smooth_value R h2 n
  Full (hSrc z) m (transg z (omegaZ z omega)) x).
Local Notation Shift z := (@current_translation_pushforward R h2 n n z).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation I := (`[0, 1] : set (real_line_metric R)).

Variable z : X.
Variable e : R.
Hypothesis he : 0 < e.
Hypothesis hz : NX z <= e.
Variable K : smooth_compact_set hNX Full.
Variable omega : DT n.
Hypothesis hOff : forall x, ~ smooth_compact_carrier K x -> tv n omega x = 0.
Hypothesis hNorm : forall x, cm n (tv n omega x) <= 1.
Local Notation tube :=
  (euclidean_closed_support_tube (smooth_compact_carrier K) e).

(** Source for [subgraph_core_translation_trace_bound]: the support
    and comass bounds of the positive-time transgression in 4.1.9,
    p. 363, for the local translation estimate in 4.5.9. *)
Local Lemma subgraph_core_translation_trace_bound x :
  cm m (transgValue z omega x) <= e.
Proof.
apply: (real_functional_norm_least
  (@current_comass_mass_dual_norm R h2 n m (transgValue z omega x))
  (ltW he)) => eta.
rewrite pairing_leftE.
pose a := pairing eta (transgValue z omega x).
pose d := e * vm m eta.
pose p t := pairing (wedge z eta) (tv n omega (x + t *: z)).
have hEta := real_seminorm_nonnegative (hVM m).1 eta.
have hWedge : vm n (wedge z eta) <= d.
  have h := @current_exterior_product_mass_bound R h2 n 1%N m
    (exterior_first_inclusion X z) eta.
  rewrite current_first_vector_mass in h.
  exact: le_trans h (ler_wpM2r hEta hz).
have hPoint t : `|p t| <= d.
  pose v := tv n omega (x + t *: z).
  have hPair := real_functional_norm_bound
    (@current_mass_pairing_norm R h2 n n (wedge z eta)) v.
  rewrite pairing_rightE in hPair.
  have hNN := real_seminorm_nonnegative (hCM n).1 v.
  have hA := @ler_wpM2r R _ hNN _ _ hWedge.
  have hB := @ler_wpM2l R d (mulr_ge0 (ltW he) hEta) _ 1
    (hNorm (x + t *: z)).
  rewrite mulr1 in hB.
  exact: le_trans hPair (le_trans hA hB).
have hAverage := @subgraph_translation_transgression_integral R h2 n m
  (Inc n omega) x z eta.
have hL := @lebesgue_scalar_is_measure R.
have hBounds : measure_almost_everywhere_on L I [set t | -d <= p t <= d].
  apply: (measure_almost_everywhere_on_implication _ _ _).2.
  apply: (measure_almost_everywhere_mono hL _
    (measure_almost_everywhere_true hL)) => t _ _.
  by rewrite /= -ler_norml; exact: hPoint.
have hI : L I = (1 : R)%:E by rewrite lebesgue_scalar_segment ?subr0 ?ler01.
have hB := @finite_subset_real_almost_constant_bounds R
  (real_line_metric R) L hL I p 1 a (-d) d
  (@lebesgue_scalar_segment_measurable R 0 1) hI hBounds hAverage.
by rewrite ler_norml; move: hB; rewrite !mulr1.
Qed.

(** Source for [subgraph_core_translation_trace_tube_path]: by the
    support bound of 4.1.18, p. 375, a point whose translation path
    meets the compact carrier belongs to its closed e-neighborhood. *)
Local Lemma subgraph_core_translation_trace_tube_path x t :
  I t -> smooth_compact_carrier K (x + t *: z) -> tube x.
Proof.
move=> ht hy.
have /andP [ht0 ht1] : (0 <= t) && (t <= 1)
  by move: ht; rewrite /= in_itv.
have hZ := real_seminorm_nonnegative hNX.1 z.
have hStep : NX ((-t) *: z) <= e.
  rewrite (real_seminorm_scale hNX.1) normrN (ger0_norm ht0).
  have h := @ler_wpM2r R (NX z) hZ t 1 ht1.
  rewrite mul1r in h.
  exact: le_trans h hz.
have h := @vector_set_sum_contains X (smooth_compact_carrier K)
  [set v | NX v <= e] (x + t *: z) ((-t) *: z) hy hStep.
by move: h; rewrite scaleNr addrK.
Qed.

(** Source for [subgraph_core_translation_trace_off]: the actual
    translation test transgression vanishes where the time path
    stays outside the test carrier, by 4.1.9, p. 363. *)
Local Lemma subgraph_core_translation_trace_off (W : set X) :
  (forall x t, I t -> smooth_compact_carrier K (x + t *: z) -> W x) ->
  forall x, ~ W x -> transgValue z omega x = 0.
Proof.
move=> hW x hx; apply: pairing_ext => eta.
rewrite (bil0r (@pairing_bilinear R X R^o m)).
have hPath t : I t -> ~ smooth_compact_carrier K (x + t *: z).
  by move=> ht hy; apply: hx; exact: hW x t ht hy.
have hAverage := @subgraph_translation_transgression_integral R h2 n m
  (Inc n omega) x z eta.
have h0 := @real_total_zero_integral R (real_line_metric R) L
  (@lebesgue_scalar_is_measure R).
have hZero := (@real_subset_integral_total R (real_line_metric R)
  L I (fun _ => 0) (fun _ => 0) (0 : R)%:E
  (fun _ _ => erefl) (fun _ _ => erefl)).2 h0.
have hVanished : is_measure_subset_integral L I
    (real_total_integrand (fun t => pairing (wedge z eta)
      (tv n omega (x + t *: z)))) (0 : R)%:E.
  apply: (@real_subset_integral_agreement R (real_line_metric R)
    L I _ _ _ _ hZero) => t ht.
  change (0 = pairing (wedge z eta) (tv n omega (x + t *: z))).
  by rewrite (@hOff _ (hPath t ht)) (bil0r (@pairing_bilinear R X R^o n)).
exact: EFin_inj (measure_integral_unique hAverage hVanished).
Qed.

Local Notation FT := (current_domain R n Full).

(** Source for [subgraph_core_translation_top_test_estimate_on]:
    fixed translation form of the local top-current estimate in
    4.5.9. Only translation paths meeting the compact test carrier
    contribute to the transgression, by 4.1.9, p. 363. *)
Theorem subgraph_core_translation_top_test_estimate_on (T : C n)
    (hB : @is_integration_representable_current R h2 n m Full hFull (bd T))
    (W : set XT) :
  measure_measurable (@current_ambient_variation R h2 n m (bd T) hB) W ->
  (forall x t, I t -> smooth_compact_carrier K (x + t *: z) -> W x) ->
  (`|cv n (Shift z T) omega - cv n T omega|%:E <= e%:E *
   @current_ambient_variation R h2 n m (bd T) hB W)%E.
Proof.
move=> hW hPath.
have hTube : compact (tube : set XT).
  exact: (@euclidean_closed_support_tube_norm_compact R n
    (smooth_compact_carrier K) e (smooth_compact_is_compact K)).
pose tubeK := @Build_smooth_compact_set R X NX hNX Full tube
  (fun _ _ => Logic.I) hTube.
have hSmooth := smooth_function_evaluation_smooth
  (@current_smooth_space_laws R h2 n Full (hSrc z) m)
  (transg z (omegaZ z omega)).
have [beta [hBeta _]] := @smooth_test_represents_with_support R X
  (A_m X R^o m) NX (cm m) hNX (hCM m) Full (E m)
  (@current_smooth_value R h2 n Full hFull m) (hE m) tubeK
  (fun x => transgValue z omega x) hSmooth
  (@subgraph_core_translation_trace_off tube
    subgraph_core_translation_trace_tube_path).
have eBeta x : tv m beta x = transgValue z omega x := hBeta x Logic.I.
have hAction : cv n (@current_translation_chain R h2 n m z (bd T)) omega =
    cv m (bd T) beta.
  apply: (@current_translation_chain_test_action R h2 n m z
    (bd T) omega beta Full openT (subsetT _)).
  move=> x hx; rewrite -current_smooth_equal_domain_test_inclusion.
  exact: hBeta x hx.
have hShift := @current_translation_positive_homotopy R h2 n z m T.
have eZero := @current_above_dimension R h2 n m.+2 (ltnSn n) Full hFull
  (@current_translation_chain R h2 n n z T).
rewrite eZero (lin0 (hom_linear
  (@current_boundary R h2 n n Full hFull))) add0r in hShift.
have eAction : cv n (Shift z T) omega - cv n T omega = cv m (bd T) beta.
  pose evaluate := @current_point_evaluation R h2 n n Full hFull omega.
  change (evaluate (Shift z T) - evaluate T = cv m (bd T) beta).
  rewrite -(linB (hom_linear evaluate)) hShift.
  exact: hAction.
rewrite eAction.
pose Q := (@set_val XT Full) @^-1` W.
pose mu := @NormalisedCurrent.measure R h2 n m Full hFull (bd T) hB.
pose xi := @NormalisedCurrent.auxiliary_density R h2 n m Full hFull (bd T) hB.
have hNR := @NormalisedCurrent.laws R h2 n m Full hFull (bd T) hB.
have hRep := normalised_distribution_representation_laws hNR.
have hm := distribution_representation_measure hRep.
have hQ : measure_measurable mu Q.
  exact: (@measure_pushforward_preimage_measurable R FT XT set_val mu W
    (fun x y h => val_inj h) hW).
pose q (x : FT) := @MultivectorDual.evaluation R X m (xi x)
  (tv m beta (set_val x)).
pose b := cv m (bd T) beta.
have hIntegral : is_measure_integral mu (real_total_integrand q) b%:E.
  exact: distribution_representation_action hRep beta.
have hZero x : ~ Q x -> q x = 0.
  move=> hx; rewrite /q eBeta
    (@subgraph_core_translation_trace_off W hPath (set_val x) hx).
  exact: lin0 (hom_linear (@MultivectorDual.evaluation R X m (xi x))).
have hCap x : `|q x| <= e.
  rewrite /q MultivectorDual.laws.
  have hPair := real_functional_norm_bound
    (@current_mass_pairing_norm R h2 n m (xi x)) (tv m beta (set_val x)).
  rewrite pairing_rightE in hPair.
  have hNN := real_seminorm_nonnegative (hCM m).1 (tv m beta (set_val x)).
  have hUnit := normalised_distribution_density_unit_bound hNR x.
  apply: (le_trans hPair); apply: (le_trans (ler_wpM2r hNN hUnit)).
  rewrite mul1r eBeta.
  exact: subgraph_core_translation_trace_bound.
change ((`|b|)%:E <= e%:E * mu Q)%E.
case: (lerP 0 b) => hb.
- rewrite (ger0_norm hb).
  apply: (@real_total_integral_supported_upper_bound R FT mu hm Q q
    b%:E e hQ he hIntegral) => [x _|]; last exact: hZero.
  exact: le_trans (ler_norm _) (hCap x).
- rewrite (ltr0_norm hb).
  have hNeg := @real_total_integral_scale R FT mu hm q b (-1) hIntegral.
  have eNeg : (fun x => -1 * q x) = fun x => - q x.
    apply: funext=> x; exact: mulN1r.
  rewrite eNeg mulN1r in hNeg.
  apply: (@real_total_integral_supported_upper_bound R FT mu hm Q
    (fun x => - q x) (-b)%:E e hQ he hNeg) => x.
  + move=> _; have h := ler_norm (- q x).
    rewrite normrN in h; exact: le_trans h (hCap x).
  by move=> hx; rewrite hZero // oppr0.
Qed.

(** Source for [subgraph_core_translation_top_test_estimate]: the
    variation on the closed support tube bounds the fixed translation
    error, as in the averaged bound of 4.5.9. *)
Theorem subgraph_core_translation_top_test_estimate (T : C n)
    (hB : @is_integration_representable_current R h2 n m Full hFull (bd T)) :
  (`|cv n (Shift z T) omega - cv n T omega|%:E <= e%:E *
   @current_ambient_variation R h2 n m (bd T) hB tube)%E.
Proof.
apply: (@subgraph_core_translation_top_test_estimate_on T hB tube).
- have [hm hr] := @current_ambient_variation_laws R h2 n m (bd T) hB.
  apply: (radon_compact_measurable hm hr).
  exact: (@euclidean_closed_support_tube_norm_compact R n
    (smooth_compact_carrier K) e (smooth_compact_is_compact K)).
exact: subgraph_core_translation_trace_tube_path.
Qed.

End SubgraphCoreTranslationTrace.
