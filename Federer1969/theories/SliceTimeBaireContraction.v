(** Federer (1969), 4.3.9 (2), p. 446: the first displayed
    test integral uses the actual Baire contraction of 4.3.1,
    p. 435. For a smooth map and a current of finite mass,
    compare it with the measurable contraction of 4.1.7,
    pp. 355–356, by their action on compact tests. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormMetricContinuity NormDifferentialUP RealMetricBackground
  NormRegularity NormOpenDomainLaws NormClassZeroWhole NormFiniteLinearBound
  NormBoundedLinearTopology InnerNorm HilbertFormCompactness ScalarCoefficients
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading ExteriorHomogeneousProducts ExteriorMaps
  AlternatingForms AlternatingDual AlternatingProduct AlternatingPairing PairingLinear
  MultivectorDualSealed CurrentDomain CurrentSpaces CurrentMassSealed CurrentCoefficientNorms
  CurrentCoefficientCompleteness CurrentDensityNormMeasurable CurrentVectorSpaces
  CurrentMapDifferential CurrentDegreeTransport CurrentCartesianZeroSwapSlice
  CurrentRepresentableDegreeTransport CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMeasurableProducts CurrentMeasurableMultiplierUP CurrentMeasurableProductCoefficients
  CurrentMeasurableMultiplierExistence CurrentBaireFormPullback
  CurrentFormPullbackOnDomain CurrentRadonSupport CurrentLipschitzCompactImage
  SmoothCompactSet SmoothTestSpaces SmoothFormPullbackUP SmoothFormPullbackSealed
  LipschitzUP LipschitzConstant OpenLocalLipschitzCompact FlatCurrentsUP FlatCurrentFinite
  CurrentContraction CurrentTestFormProduct
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureIntegralAbsolute MeasureBoundedConvergence
  PartialAbsolutePartsGraph PartialExtendedOrderLoci PartialDominatedConvergence PartialFunctionBasic
  MeasurableFunctionUP MeasurableGraphEquivalence MeasurableTotalBasic
  BorelFunctionBasic OpenCurrentDensityUP
  SummableRealFunctionUP SummableRealArithmetic ExtendedRealOrderLimit ExtendedIncreasingLimitSupremum
  RealTotalIntegralLimits BaireFunctionUP BaireFunctions BairePostcomposition PointwiseLimit
  CurrentContinuousTestApproximation MapSliceTopAction MapSliceBallForm MapSliceImage MapSliceCurrent
  MapSliceFormLimit MapSliceSmoothContraction SlicePropertiesRestrictionFunction
  SliceRectifiableTestBaire SliceRectifiableTopForm SliceRectifiableRetraction
  SliceRectifiableContractionScalar SliceRectifiableContractionClosure
  SliceRectifiableContractionDominator SliceRectifiableContractionGenerator
  SliceTimeDegreeTransport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceTimeBaireContraction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N n p : nat.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation Full := (fun _ : Y => True).
Local Notation hFull := (fun (y : Y) (_ : True) =>
  @norm_full_domain_interior R Y NY y).
Local Notation A := (A_m Y R^o n).
Local Notation AN := (@current_form_comass R h2 n n).
Local Notation hAN := (@current_form_comass_real_norm R h2 n n).
Local Notation AM := (real_norm_metric_space hAN).
Local Notation DY := (@current_test_space R h2 n Full hFull n).
Local Notation tvY := (@current_test_value R h2 n Full hFull n).
Local Notation Omega := (map_slice_volume_form h2 n).
Local Notation c := (@slice_rectifiable_top_coefficient R n).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R N U).
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation DX := (@current_test_space R h2 N U hU p).
Local Notation tvX := (@current_test_value R h2 N U hU p).
Local Notation valX := (@current_value R h2 N U hU p).
Local Notation incX := (smooth_test_inclusion (@current_smooth_space_laws R h2 N U hU p)).
Local Notation incY := (smooth_test_inclusion (@current_smooth_space_laws R h2 n Full hFull n)).
Variable h : X -> Y.
Hypothesis hL : @is_locally_metric_lipschitz R XT YT U h.
Hypothesis hh : norm_class_all_orders hNX hNY U h.
Local Notation hhI := (fun (z : X) (_ : U z) => Logic.I).
Local Notation Dh z := (@current_map_differential R N n U h z).
Local Notation ph := (@SmoothFormPullback.operator R h2 N n n U Full hU hFull h hhI hh).
Variable P : C (p+n).
Hypothesis hPF : @is_flat_current R h2 N (p+n) U hU P.
Hypothesis hRep : @is_integration_representable_current R h2 N (p+n) U hU P.
Local Notation mu := (@NormalisedCurrent.measure R h2 N (p+n) U hU P hRep).
Local Notation xi := (@NormalisedCurrent.auxiliary_density R h2 N (p+n) U hU P hRep).
Local Notation S phi := (@map_slice_form_contraction R h2 N n p U hU h hL P hPF phi).
Local Notation Fn phi psi := (@map_slice_functional R h2 N n p U hU h hL P hPF phi psi).
Local Notation bb := (@is_map_slice_bounded_baire_form R h2 n).
Local Notation Wedge a b := (form_wedge h2 (scalar_bilinear R) a b).
Local Notation e := (addnC p n).
Local Notation Tr := (@current_degree_transport R h2 N U hU (p+n) (n+p) e).
Local Notation hRep' := (@represented_current_degree_transport R h2 N U hU (p+n) (n+p) e P hRep).
Local Notation mu' := (@NormalisedCurrent.measure R h2 N (n+p) U hU (Tr P) hRep').
Local Notation xi' := (@NormalisedCurrent.auxiliary_density R h2 N (n+p) U hU (Tr P) hRep').
Let hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N (p+n) U hU P hRep).
Let hm := distribution_representation_measure hBase.
Let hr := distribution_representation_radon hBase.
Let hTransport := @slice_time_normalised_transport R h2 N U hU (p+n) (n+p) e P hRep hRep'.
Local Notation Pull phi := (@current_form_pullback_on_domain R N n n U Full h phi).

(** Source for [slice_time_baire_pairing]: the displayed
    wedge test of Federer 4.3.9 (2), p. 446, before splitting
    the time direction. The degrees [p+n] and [n+p] agree. *)
Definition slice_time_baire_pairing (phi : Y -> A) (psi : DX) (z : UT) :=
  pairing (xi z) (form_reindex (esym e)
    (Wedge (A_m_dual (hom_as_linear (Dh (set_val z))) (phi (h (set_val z))))
      (tvX psi (set_val z)))).
Local Notation I := slice_time_baire_pairing.

(** Source for [slice_time_top_pairing_scale]: the top exterior
    degree is one-dimensional, Federer 1.3.4, p. 16.
    Scaling the inserted top form scales the displayed
    test integrand of 4.3.9 (2), p. 446. *)
Local Lemma slice_time_top_pairing_scale (phi : Y -> A) psi z :
  I phi psi z = c (phi (h (set_val z))) * I (fun _ => Omega) psi z.
Proof.
rewrite /slice_time_baire_pairing.
rewrite {1}(slice_rectifiable_top_decomposition h2 (phi (h (set_val z)))).
rewrite (slice_rectifiable_linear_scale (@A_m_dual_linear _ _ _ _ _ n)).1.
rewrite (slice_rectifiable_linear_scale
  ((form_wedge_bilinear h2 X (scalar_bilinear R) n p).1 (tvX psi (set_val z)))).1.
rewrite (slice_rectifiable_linear_scale (@form_reindex_linear R X R^o _ _ (esym e))).1.
by rewrite -pairing_rightE linearZ pairing_rightE.
Qed.

(** Source for [slice_time_pulled_baire_summable]: local summability
    of the pulled-back bounded Baire form in Federer 4.1.7's
    projection formula, p. 359, and measurable contraction,
    pp. 355–356. *)
Local Lemma slice_time_pulled_baire_summable (phi : Y -> A) (hPhi : bb phi) :
  is_locally_summable_current_field
    (@current_form_comass_real_norm R h2 N n) mu' (Pull phi).
Proof.
have [B [hB hBound]] := hPhi.2.
have hPhiD : @is_baire_function R (current_domain R n Full) AM
    (fun y : current_domain R n Full => (phi (set_val y) : AM)).
  apply: (@slice_baire_precomposition R (current_domain R n Full) YT AM
    set_val (fun y => (phi y : AM))); last exact: hPhi.1.
  exact: initial_continuous.
have hBase' := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N (n+p) U hU (Tr P) hRep').
exact: (@current_baire_form_pullback_locally_summable R h2 N n n U Full hU hFull
  h hhI hh mu' (distribution_representation_measure hBase')
  (distribution_representation_radon hBase') phi B hPhiD hB (fun y _ => hBound y)).
Qed.

(** Source for [slice_time_wedge_integral]: the test action
    of the measurable contraction of Federer 4.1.7,
    pp. 355–356. *)
Local Lemma slice_time_wedge_integral (phi : Y -> A) (hPhi : bb phi) (psi : DX) :
  exists a : R, is_measure_integral mu (real_total_integrand (I phi psi)) a%:E.
Proof.
have hIntegral := @current_measurable_contraction_action R h2 N n p U hU
  (Tr P) hRep' (Pull phi) (slice_time_pulled_baire_summable hPhi) psi.
rewrite hTransport.1 in hIntegral.
eexists.
eapply measure_integral_graph_equivalent; last exact: hIntegral.
move=> z a.
rewrite !real_total_integrand_graph hTransport.2 current_pairing_degree_reindex
  (@current_form_pullback_on_domain_actual R N n n U Full h phi hhI hh z).
by [].
Qed.

(** Source for [slice_time_baire_projection_mass_measurable]:
    the first weight in Federer 4.3.9 (2), pp. 445–446,
    is the mass of a linear exterior image of the measurable
    contracted coefficient of 4.1.7, pp. 355–356 and 359. *)
Lemma slice_time_baire_projection_mass_measurable d
    (L : {linear X -> R_n R d}) (phi : Y -> A) (hPhi : bb phi) :
  is_measure_measurable_function mu (partial_function_total
    (fun z : UT => (@current_vector_mass R h2 d p (exterior_power_map L p
      (@current_density_form_contraction R h2 N n p
        (exterior_reindex e (xi z))
        (A_m_dual (hom_as_linear (Dh (set_val z))) (phi (h (set_val z))))))
      : real_line_metric R))).
Proof.
pose D := exterior_power X p.
pose E := exterior_power (R_n R d) p.
pose ND := @current_vector_mass R h2 N p.
pose NE := @current_vector_mass R h2 d p.
pose hND := @current_vector_mass_real_norm R h2 N p.
pose hNE := @current_vector_mass_real_norm R h2 d p.
pose F := @current_density_form_contraction R h2 N n p.
pose density z := F (xi' z) (Pull phi z).
have hField := @current_measurable_multiplier_density_integrable R h2 N (n+p) p U hU
  (A_m X R^o n) (@current_form_comass R h2 N n) (@current_form_comass_real_norm R h2 N n)
  (@current_form_separable R h2 N n) F (@current_density_form_contraction_bounded R h2 N n p)
  (Tr P) hRep' (Pull phi) (slice_time_pulled_baire_summable hPhi).
have hBase' := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N (n+p) U hU (Tr P) hRep').
have hMeas := @current_density_mass_topology_measurable R h2 N p UT mu'
  (distribution_representation_measure hBase') density hField.1.
rewrite hTransport.1 in hMeas.
pose Lp := hom_of_linear (exterior_power_map L p).
have [s [b hb]] := @current_vector_finite_basis R h2 N p.
have hLp : norm_bounded_linear ND NE Lp.
  exact: (@norm_finite_linear_bounded R D E ND NE hND hNE s b hb Lp).
have hLc := @norm_bounded_linear_continuous R D E ND NE hND hNE Lp hLp.
have hNorm : continuous (fun a : real_norm_metric_space hND => (NE (Lp a) : real_line_metric R)).
  move=> a.
  exact: (continuous_comp (hLc a) (@real_norm_metric_norm_continuous R E NE hNE (Lp a))).
have hNew := @measurable_total_borel_postcomposition R UT (real_norm_metric_space hND)
  (real_line_metric R) mu hm density (fun a => NE (Lp a)) hMeas (continuous_borel_function hNorm).
apply: (@measurable_function_graph_equivalent R UT (real_line_metric R) mu _ _ _ hNew).
move=> z a.
rewrite /= /density hTransport.2 (@current_form_pullback_on_domain_actual R N n n
  U Full h phi hhI hh z).
by [].
Qed.

(** Source for [slice_time_wedge_smooth_test]: the smooth-test
    agreement of Federer 4.3.1, p. 435, evaluated with the
    wedge test of 4.1.7, p. 355. *)
Local Lemma slice_time_wedge_smooth_test (phi : DY) (psi : DX) :
  is_measure_integral mu (real_total_integrand (I (tvY phi) psi))
    (valX (S (tvY phi)) psi)%:E.
Proof.
rewrite (@federer_4_3_1_smooth_contraction R h2 N n p U hU h hL hh P hPF phi)
  current_contraction_evaluation current_degree_transport_evaluation.
pose test := @current_test_degree_transport R h2 N U hU (n+p) (p+n) (esym e)
  (@current_test_form_product R h2 N n p U hU (ph (incY phi)) psi).
apply: (@measure_integral_graph_equivalent R UT mu _ _ _ _
  (distribution_representation_action hBase test)).
move=> z a.
rewrite !real_total_integrand_graph MultivectorDual.laws.
change ((pairing (xi z) (@current_test_value R h2 N U hU (p+n) test (set_val z)))%:E = a
  <-> (I (tvY phi) psi z)%:E = a).
rewrite /test current_test_degree_transport_values
  (@current_test_form_product_values R h2 N n p U hU (ph (incY phi)) psi (set_val z) (set_valP z)).
rewrite (@smooth_form_pullback_values R N n n U Full _ _
  (@current_smooth_value R h2 n Full hFull n) (@current_smooth_value R h2 N U hU n)
  h ph (@SmoothFormPullback.laws R h2 N n n U Full hU hFull h hhI hh)
  (incY phi) (set_val z) (Dh (set_val z)) (set_valP z)
  (@current_map_differential_actual R N n U h hh (set_val z) (set_valP z))).
by [].
Qed.

Hypothesis hFinite : (@CurrentMass.value R h2 N (p+n) U hU P < +oo)%E.
Local Notation Q := (fun (phi : Y -> A) (psi : DX) =>
  is_measure_integral mu (real_total_integrand (I phi psi)) (valX (S phi) psi)%:E).

(** Source for [slice_time_wedge_sequence_limit]: Federer 4.3.1,
    p. 436, gives convergence of the actual contractions.
    Federer 2.4.9, p. 85, gives convergence of their
    wedge integrals, dominated by the absolute integral of
    the wedge with a fixed constant volume form. *)
Local Lemma slice_time_wedge_sequence_limit (K : smooth_compact_set hNX U)
    (hK : @is_flat_current_supported_in R h2 N (p+n) U hU K P)
    (psi : DX) (phis : nat -> Y -> A) (phi : Y -> A) (D : R) :
  (forall j, bb (phis j)) -> bb phi -> (forall j, Q (phis j) psi) ->
  (forall j x, smooth_compact_carrier K x -> AN (phis j (h x)) <= D) ->
  (forall x, smooth_compact_carrier K x -> forall eps : R, 0 < eps ->
    exists M : nat, forall j, (M <= j)%N -> AN (phis j (h x) - phi (h x)) < eps) ->
  Q phi psi.
Proof.
move=> hPhis hPhi hInt hBound hConv.
have [B [hB hPhiBound]] := hPhi.2.
have hKL := @norm_open_local_lipschitz_compact R X Y NX NY hNX hNY U h
  (smooth_compact_carrier K) hU hL (smooth_compact_is_compact K)
  (smooth_compact_in_domain K).
have hLeast := metric_lipschitz_constant_specification hKL.
have hDifference j := map_slice_bounded_baire_difference (hPhis j) hPhi.
have hBD j x : smooth_compact_carrier K x -> AN (phis j (h x) - phi (h x)) <= D + B.
  move=> hx; apply: (le_trans (real_seminorm_triangle hAN.1 _ _)).
  rewrite (real_seminorm_negate hAN.1).
  exact: lerD (hBound j x hx) (hPhiBound (h x)).
have hLim := @map_slice_functional_sequence_limit R h2 N n p U hU h hL K _
  hLeast P hK hFinite hPF (fun j y => phis j y - phi y) (D+B) hDifference hBD hConv.
have hValue chi (hc : bb chi) : valX (S chi) psi = Fn chi psi.
  exact: (@map_slice_form_contraction_value R h2 N n p U hU h hL P hPF chi hc psi).
have hLeft : extended_order_limit (fun j => (valX (S (phis j)) psi)%:E)
    (valX (S phi) psi)%:E.
  apply: slice_rectifiable_real_order_limit => eps heps.
  have [M hM] := hLim eps heps.
  exists M=> j hj.
  rewrite (hValue _ (hPhis j)) (hValue _ hPhi).
  rewrite -(@map_slice_functional_difference R h2 N n p U hU h hL P hPF
    (phis j) phi psi (hPhis j) hPhi).
  exact: hM j hj psi.
have [_ hOmega] := slice_rectifiable_top_comass h2 Omega.
have hBOmega : bb (fun _ => Omega).
  split; first by apply: continuous_baire_function; exact: cst_continuous.
  exists (AN Omega); split; first exact: ltW hOmega.
  by move=> y; rewrite lexx.
pose H z := (`|D| / AN Omega) * `|I (fun _ => Omega) psi z|.
have hH : is_measure_summable mu (real_total_integrand H).
  apply: (@summable_real_scale R UT mu hm
    (fun z => `|I (fun _ => Omega) psi z|) (`|D| / AN Omega)).
  apply: (@summable_real_absolute R UT mu hm (I (fun _ => Omega) psi)).
  exact: slice_time_wedge_integral hBOmega psi.
have hKae : measure_almost_everywhere mu
    [set z : UT | smooth_compact_carrier K (set_val z)].
  have hSpt := @current_radon_outside_support_null R h2 N (p+n) U hU P hRep.
  apply: (measure_almost_everywhere_mono hm _ hSpt)=> z hz.
  exact: (@flat_current_supported_support R h2 N (p+n) U hU K P hK (set_val z) hz).
have hCoefficient v : `|c v| = AN v / AN Omega.
  have [hv _] := slice_rectifiable_top_comass h2 v.
  by rewrite hv mulfK // gt_eqF.
have hDom j : measure_almost_everywhere mu (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand (I (phis j) psi)))
    (real_total_integrand H)).
  apply: (measure_almost_everywhere_mono hm _ hKae)=> z hz.
  exists (`|I (phis j) psi z|)%:E,(H z)%:E; split.
  - exists (I (phis j) psi z)%:E; split; first exact/real_total_integrand_graph.
    by rewrite abse_EFin.
  split; first exact/real_total_integrand_graph.
  rewrite lee_fin /H slice_time_top_pairing_scale normrM hCoefficient.
  apply: ler_wpM2r; first exact: normr_ge0.
  apply: ler_wpM2r; first by rewrite invr_ge0 ltW.
  exact: le_trans (hBound j _ hz) (ler_norm D).
have hCvg : measure_almost_everywhere mu (partial_extended_convergence_locus
    (fun j => real_total_integrand (I (phis j) psi)) (real_total_integrand (I phi psi))).
  apply: (measure_almost_everywhere_mono hm _ hKae)=> z hz.
  exists (fun j => (I (phis j) psi z)%:E),(I phi psi z)%:E; split.
  - by move=> j; apply/real_total_integrand_graph.
  split; first exact/real_total_integrand_graph.
  apply: (@slice_rectifiable_real_order_limit R _ _
    (`|I (fun _ => Omega) psi z| / AN Omega))=> eps heps.
  have [M hM] := hConv _ hz eps heps.
  exists M=> j hj.
  rewrite (slice_time_top_pairing_scale (phis j)) (slice_time_top_pairing_scale phi) -mulrBl.
  have -> : c (phis j (h (set_val z))) - c (phi (h (set_val z))) =
      c (phis j (h (set_val z)) - phi (h (set_val z))).
    by rewrite [in RHS]addrC -scaleN1r slice_rectifiable_top_coefficient_linear mulN1r addrC.
  rewrite normrM hCoefficient.
  set v := `|I (fun _ => Omega) psi z|.
  set b := AN (phis j (h (set_val z)) - phi (h (set_val z))).
  have -> : b / AN Omega * v = v / AN Omega * b by ring.
  apply: ler_wpM2l; last exact: ltW (hM j hj).
  exact: divr_ge0 (normr_ge0 _) (ltW hOmega).
have [b hb] := slice_time_wedge_integral hPhi psi.
have [values [errors [limit [hValues [hLimit [_ [_ hValueLimit]]]]]]] :=
  @measure_bounded_convergence R UT mu hm _ _ _ hH
    (fun j => (hInt j).1) hb.1 hDom hCvg.
have hValues' : values = fun j => valX (S (phis j)) psi.
  by apply: funext=> j; exact: EFin_inj (measure_integral_unique (hValues j) (hInt j)).
rewrite hValues' in hValueLimit.
have <- : limit = valX (S phi) psi.
  exact: EFin_inj (extended_order_limit_unique hValueLimit hLeft).
exact: hLimit.
Qed.

(** Source for [slice_time_baire_test_action]: the first equality
    of Federer 4.3.9 (2), p. 446, before replacing the projected
    spatial test. The extension from smooth tests uses the
    definition of a Baire class in 2.2.15, p. 70, and bounded
    convergence as in 4.3.1, p. 436. *)
Lemma slice_time_baire_test_action (phi : Y -> A) (hPhi : bb phi) (psi : DX) :
  Q phi psi.
Proof.
have [K hK] := hPF.
pose KY := @current_lipschitz_compact_image R N n U Full hU h hhI hL K.
have hImage x : smooth_compact_carrier K x -> smooth_compact_carrier KY (h x).
  by move=> hx; rewrite /KY current_lipschitz_compact_image_carrier; exists x.
pose r B := @slice_rectifiable_retraction R A AN B.
pose G := [set w : YT -> AM | is_baire_function w /\
  forall B : R, 0 < B -> Q (fun y => r B (w y)) psi].
have hRc B : 0 < B -> continuous (fun v : AM => (r B v : AM)).
  by move=> hB; exact: slice_rectifiable_retraction_continuous.
have hRb B v : 0 < B -> AN (r B v) <= B.
  by move=> hB; exact: (@slice_rectifiable_retraction_bound R A AN hAN B hB v).
have hG : is_baire_class G.
  move=> f g hf hfg.
  have hg := baire_function_pointwise_limit (fun j => (hf j).1) hfg.
  split=> // B hB.
  apply: (@slice_time_wedge_sequence_limit K hK psi
    (fun j y => r B (f j y)) (fun y => r B (g y)) B).
  - move=> j; split.
    + exact: (@baire_continuous_postcomposition R YT AM AM
        (fun v : AM => (r B v : AM)) (hRc B hB) (f j) (hf j).1).
    by exists B; split; [exact: ltW|move=> y; exact: hRb].
  - split.
    + exact: (@baire_continuous_postcomposition R YT AM AM
        (fun v : AM => (r B v : AM)) (hRc B hB) g hg).
    by exists B; split; [exact: ltW|move=> y; exact: hRb].
  - by move=> j; exact: (hf j).2 B hB.
  - by move=> j x _; exact: hRb.
  move=> x _ eps heps.
  exact: (slice_rectifiable_pointwise_eps
    (pointwise_limit_continuous_postcomposition hfg (hRc B hB)) (h x) heps).
have hGcont w : continuous w -> G w.
  move=> hw; split; first exact: continuous_baire_function.
  move=> B hB.
  pose a y := r B (w y).
  have ha : continuous (fun y : YT => (a y : AM)).
    by move=> y; exact: continuous_comp (hw y) (hRc B hB (w y)).
  have hba : bb a.
    split; first exact: continuous_baire_function ha.
    by exists B; split; [exact: ltW|move=> y; exact: hRb].
  have hca := @norm_continuous_whole_class_zero R Y A NY AN hNY hAN a ha.
  (* Uniform test approximation on h(K), Federer 4.1.5, p. 349. *)
  have [Pt hPt] := @current_continuous_test_approximation R h2 n n Full hFull KY a hca.
  have [d [hd hD]] := hPt 1 ltr01.
  have [he hM] := slice_rectifiable_vanishing_step hd.
  apply: (@slice_time_wedge_sequence_limit K hK psi
    (fun j => tvY (Pt (d / (j.+2)%:R))) a (1+B)).
  - by move=> j; exact: slice_rectifiable_test_form_baire.
  - exact: hba.
  - by move=> j; exact: slice_time_wedge_smooth_test.
  - move=> j x hx.
    have hApprox := hD _ (he j).1 (he j).2 _ (hImage x hx).
    have hTriangle := real_seminorm_triangle hAN.1
      (tvY (Pt (d / (j.+2)%:R)) (h x) - a (h x)) (a (h x)).
    rewrite subrK in hTriangle.
    have := hRb B (w (h x)) hB.
    lra.
  move=> x hx eps heps.
  have [delta [hdelta hDelta]] := hPt eps heps.
  have [M hMd] := hM delta hdelta.
  exists M=> j hj.
  exact: (hDelta _ (he j).1 (hMd j hj) _ (hImage x hx)).
have [B0 [hB00 hB0]] := hPhi.2.
have hB1 : 0 < B0 + 1 by lra.
have hphiG := baire_family_least (baire_functions_specification YT AM) hG hGcont hPhi.1.
have := hphiG.2 _ hB1.
suff -> : (fun y => r (B0+1) (phi y)) = phi by [].
apply: funext=> y; apply: slice_rectifiable_retraction_fixed=> //.
by have := hB0 y; lra.
Qed.
End SliceTimeBaireContraction.
