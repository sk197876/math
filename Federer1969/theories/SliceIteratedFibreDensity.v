(** Federer (1969), 4.3.5, p. 442: compact top-degree tests
    determine the scalar density on a summable second-coordinate
    section. The identification gives the Baire ball actions
    at every radius. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct FiniteCoordinates FiniteExteriorPowers
  ExteriorGrading AlternatingPairing PairingLinear CurrentDensityAction
  EuclideanLebesgueDimensions CurrentDomain CurrentSpaces CurrentCoefficientNorms
  CurrentPointEvaluation CurrentEvaluation CurrentAboveDimension NormalCurrentsUP
  CurrentFlatNorm CurrentFlatNormalNullFilling CurrentFlatDualSeminormBasic
  CurrentFlatFormSeminormLaws CurrentMassSealed FlatCurrentsUP SmoothCompactSet
  CurrentLipschitzLebesgueActionDensity CompactSummableMultivectors
  CompactSummableMultivectorAmbient CompactSummableMultivectorDensity
  CompactSummableMultivectorSupport CompactSummableFullCurrentAction
  CompactSummableAmbientFieldRepresentative CompactSummableFieldSealed
  CompactSummableFieldLaws MeasureUP MeasureSubsetIntegral MeasureIntegralUP
  MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  PartialFunctionBasic MeasurableFunctionUP RealMetricBackground
  SummableRealFunctionUP MetricClosedBalls MapSliceBallForm MapSliceTopAction
  SliceTopScalarDensity SliceIteratedTopTests.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIteratedFibreDensity.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable v : nat.
Local Notation Z := (R_n R v).
Local Notation N := (inner_norm (@euclidean_inner_productP R v)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R v)).
Local Notation M := (real_norm_metric_space hN).
Local Notation Full := (fun _ : Z => True).
Local Notation hFull := (fun (x : Z) (_ : True) =>
  @norm_full_domain_interior R Z N x).
Local Notation Leb := (@euclidean_lebesgue_measure R v).
Local Notation hLeb := (euclidean_lebesgue_is_measure R v).
Local Notation C := (@current_space R h2 v Full hFull v).
Local Notation D := (@current_test_space R h2 v Full hFull v).
Local Notation test := (@current_value R h2 v Full hFull v).
Local Notation tv := (@current_test_value R h2 v Full hFull v).
Local Notation Flat := (@is_flat_current R h2 v v Full hFull).
Local Notation spt := (@current_support R h2 v Full hFull v).
Local Notation B y r := (@metric_closed_ball R [the metricType R of M] y r).
Local Notation coef := (@slice_iterated_top_form_coefficient R v).
Local Notation top := (e_lambda (@coordinate_basis R v) (ord_tuple v)).
Local Notation VV := (exterior_power Z v).
Local Notation VN := (@current_vector_mass R h2 v v).
Local Notation hVN := (@current_vector_mass_real_norm R h2 v v).
Local Notation fv := (@compact_summable_field_value R M VV VN hVN Leb hLeb).
Local Notation density f Q := (@is_current_density_action R h2 v v Leb (fv f) Q).
Variable K : smooth_compact_set hN Full.
Local Notation FK := (@current_flat_norm R h2 v v Full hFull K).
Local Notation Ftest := (@current_flat_test_seminorm R h2 v v Full hFull K).
Local Notation hFtest := (@current_flat_test_is_seminorm R h2 v v Full hFull K).

(** Source for [slice_iterated_top_current_equal_on_dense_tests]:
    the top-degree fibre currents of Federer 4.3.5, p. 442, can
    be identified on a test family dense for F_K. The finite
    flat test bound is Federer 4.1.12, pp. 367–368. *)
Local Lemma slice_iterated_top_current_equal_on_dense_tests (E : set D)
    (Q P : C) (a b : R) :
  (forall theta e, 0 < e -> exists chi, E chi /\ Ftest (theta - chi) < e) ->
  FK Q = a%:E -> FK P = b%:E ->
  (forall theta, E theta -> test Q theta = test P theta) ->
  Q = P.
Proof.
move=> hE hQ hP hAgree.
have ha : 0 <= a by rewrite -lee_fin -hQ; exact: current_flat_dual_nonnegative.
have hb : 0 <= b by rewrite -lee_fin -hP; exact: current_flat_dual_nonnegative.
apply: (@current_values_extensional R h2 v v Full hFull)=> theta.
apply/eqP; rewrite -subr_eq0 -normr_le0.
apply/ler_addgt0Pr=> e he; rewrite add0r.
pose d := a + b + 1.
have hd : 0 < d by rewrite /d ltr_wpDl // addr_ge0.
have [chi [hChi hChiD]] := hE theta (e / d) (divr_gt0 he hd).
have hVal : test Q theta - test P theta =
    test Q (theta - chi) - test P (theta - chi).
  by rewrite (linB (hom_linear (test Q))) (linB (hom_linear (test P)))
    (hAgree chi hChi) opprB addrA subrK.
rewrite hVal.
have hQa := current_flat_dual_finite_bound hQ (theta - chi).
have hPb := current_flat_dual_finite_bound hP (theta - chi).
have hSum := lerD hQa hPb.
rewrite -mulrDl in hSum.
have hD : a + b <= d by rewrite /d lerDl.
have hMul := ler_wpM2r (real_seminorm_nonnegative hFtest (theta - chi)) hD.
rewrite (ltr_pdivlMr _ _ hd) mulrC in hChiD.
exact: (le_trans (ler_normB _ _) (le_trans hSum (le_trans hMul (ltW hChiD)))).
Qed.

(** Source for [slice_iterated_fibre_density]: the scalar
    second-coordinate fibre used in Federer 4.3.5, p. 442.
    Equality of the actual top-density integrals follows from
    equality on dense compact smooth tests, using 4.1.12,
    pp. 367–368, and the density current of 4.1.18, p. 375. *)
Lemma slice_iterated_fibre_density (E : set D) (Q : C) (u : Z -> R) :
  Flat Q -> spt Q `<=` smooth_compact_carrier K ->
  is_measure_summable Leb (real_total_integrand u) ->
  is_measure_measurable_function Leb
    (partial_function_total (fun z : M => (u z : real_line_metric R))) ->
  (forall z, ~smooth_compact_carrier K z -> u z = 0) ->
  (forall theta e, 0 < e -> exists chi, E chi /\ Ftest (theta - chi) < e) ->
  (forall theta, E theta -> is_measure_integral Leb
    (real_total_integrand (fun z => u z * coef (tv theta z))) (test Q theta)%:E) ->
  forall y r, is_measure_subset_integral Leb (B y r) (real_total_integrand u)
    (map_slice_top_action Q (map_slice_ball_form h2 y r))%:E.
Proof.
move=> hQ hQK hu huMeas huOff hDense hAct y r.
have [g hG] := map_slice_top_density_exists hQ.
have [sigma [hRaw hCoef]] := @slice_top_scalar_density R h2 v Full hFull K u
  huMeas hu huOff.
pose P := @compact_summable_multivector_current R h2 v v Full hFull sigma.
have hPdens := @compact_summable_full_current_action R h2 v v sigma.
have [f [hf _]] := compact_summable_ambient_field_representative sigma.
have hDens : density f P by rewrite hf.
have hPK : spt P `<=` smooth_compact_carrier K.
  apply: (@compact_summable_multivector_current_support R h2 v v Full hFull sigma K).
  move=> x hx.
  rewrite -compact_summable_multivector_ambient_inside hRaw (huOff (set_val x) hx).
  by rewrite scale0r.
have hActP theta : is_measure_integral Leb
    (real_total_integrand (fun z => u z * coef (tv theta z))) (test P theta)%:E.
  have h := hPdens theta; rewrite hRaw in h.
  apply: (measure_integral_graph_equivalent _ h)=> z a.
  by rewrite !real_total_integrand_graph -pairing_leftE linearZ_LR pairing_leftE.
have hFill (S : @current_space R h2 v Full hFull v.+1) :
    @is_normal_current R h2 v Full hFull v.+1 S ->
    @current_support R h2 v Full hFull v.+1 S `<=` smooth_compact_carrier K -> S = 0.
  (* Federer 4.1.10, p. 364: currents above the ambient dimension vanish. *)
  by move=> _ _; exact: (@current_above_dimension R h2 v v.+1 (ltnSn v) Full hFull S).
have hMassQ := map_slice_top_density_mass hG.
have hMassP := map_slice_top_density_mass hDens.
have hFQ := @current_flat_equals_mass_no_normal_fillings R h2 v v Full hFull
  K hFill Q hQK (ltac:(by rewrite hMassQ ltry)).
have hFP := @current_flat_equals_mass_no_normal_fillings R h2 v v Full hFull
  K hFill P hPK (ltac:(by rewrite hMassP ltry)).
rewrite hMassQ in hFQ; rewrite hMassP in hFP.
have hQP : Q = P.
  apply: (slice_iterated_top_current_equal_on_dense_tests hDense hFQ hFP)=> theta hTheta.
  exact: EFin_inj (measure_integral_unique (hAct theta hTheta) (hActP theta)).
have hBall := @map_slice_ball_subset_integral R h2 v P f y r hDens.
by rewrite hf hCoef -hQP in hBall.
Qed.

End SliceIteratedFibreDensity.
