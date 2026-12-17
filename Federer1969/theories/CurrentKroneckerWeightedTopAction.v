(** Federer (1969), 4.3.20, p. 463. A smooth scalar weight
    in the original top-degree ball action multiplies the
    original Lebesgue density pointwise. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom TensorUP Bilinear RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormOpenDomainLaws NormClassZeroTopology NormBoundedLinearTopology
  NormCompactFunctionBound InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  RealMetricBackground ScalarNormExtendedEmbedding EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  EuclideanBallVolume
  MetricClosedBalls MetricOpenShrinking EuclideanNormClosedBalls FiniteCoordinates
  ExteriorGrading FiniteExteriorPowers ExteriorDeterminant AlternatingForms AlternatingZero AlternatingPairing
  CovectorProducts EuclideanCoordinateForms EuclideanTopScalarCoordinate
  CurrentSpaces CurrentEvaluation CurrentCoefficientNorms CurrentZeroCovectorMaps
  CurrentContraction CurrentTestFormProduct CurrentDensityAction
  CurrentSummableDensityLocal TopDensityOpenAlmostConstancy
  CurrentSupportGeometry CurrentSupportExtensionality CurrentSupportAgreement
  SmoothFunctionSpaceUP EuclideanFundamentalCurrent FlatCurrentsUP ZeroFormScalarProduct
  MapSliceBallForm MapSliceTopAction MapSliceMassBound CompactSummableFieldSealed
  CompactSummableFieldLaws CompactSummableFieldRepresentation CompactSummableFieldIntegral
  CurrentCoefficientCompleteness CurrentVectorCompleteness MeasurableScalarVectorProduct TotalVectorNormIntegrability
  MeasureLpMembershipUP MeasureLpNorm TotalVectorIntegralDomination
  VectorDaniellPairingMeasurability MeasureStepIntegralIdentification
  MeasurableTotalCutoff MeasurableFunctionUP BorelFunctionBasic TopologicalBorel
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralAlmostEquality MeasureIntegralUniqueness MeasureCharacteristicIntegral
  RealSubsetIntegralGraph MeasureSubsetIntegral SummableRealFunctionUP SummableRealArithmetic
  PartialFunctionUP PartialFunctionBasic CharacteristicFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentKroneckerWeightedTopAction.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation M := (real_norm_metric_space hN).
Local Notation U := (@setT X).
Local Notation hU := (fun x : X => fun _ : True => @norm_full_domain_interior R X N x).
Local Notation C := (@current_space R h2 n U hU n).
Local Notation spt := (@current_support R h2 n U hU n).
Local Notation tv := (@current_test_value R h2 n U hU n).
Local Notation S := (@current_smooth_space R h2 n U hU 0%N).
Local Notation sv := (@current_smooth_value R h2 n U hU 0%N).
Local Notation coef := (@current_zero_form_coefficient R n).
Local Notation weight chi := (fun x => coef (sv chi x)).
Local Notation Cut := (@current_contraction R h2 n 0%N n U hU).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation V := (exterior_power X n).
Local Notation VN := (@current_vector_mass R h2 n n).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n n).
Local Notation WA := (@CompactSummableField.space R M V VN hVN Leb hLeb).
Local Notation field_value := (@compact_summable_field_value R M V VN hVN Leb hLeb).
Local Notation density := (@is_current_density_action R h2 n n Leb).
Local Notation E := (@euclidean_fundamental_current R h2 n).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation volume := (@map_slice_volume_form R h2 n).
Local Notation Ball r := (@metric_closed_ball R M 0 r).
Local Notation ball_form r := (@map_slice_ball_form R h2 n 0 r).

(** Source for [current_kronecker_smooth_weight_data]: smoothness
    of the scalar tests in Federer 4.3.20, p. 463, means continuity
    of their actual scalar coefficient, by 4.1.1, pp. 343–344. *)
Lemma current_kronecker_smooth_weight_data (chi : S) :
  is_measure_measurable_function Leb
    (partial_function_total (fun x : M => (weight chi x : real_line_metric R))) /\
  forall K : set M, compact K -> exists a : R, 0<=a /\ forall x, K x -> `|weight chi x|<=a.
Proof.
pose A := A_m X R^o 0%N.
pose AN := @current_form_comass R h2 n 0%N.
pose hAN := @current_form_comass_real_norm R h2 n 0%N.
have hClass := norm_class_continuous ((smooth_function_evaluation_smooth
  (@current_smooth_space_laws R h2 n U hU 0%N) chi) 0%N).
have hForm : continuous (fun x : M => (sv chi x : real_norm_metric_space hAN)).
  move=> x; exact: (@norm_class_zero_continuous_at R X A N AN hN hAN U (sv chi) x hClass Logic.I).
have hLinear := @norm_bounded_linear_continuous R A R^o AN (fun t:R^o=>`|t|)
  hAN (@scalar_absolute_value_norm R) coef (@current_zero_form_coefficient_bounded R h2 n).
have hScalar : continuous (fun x : M => (weight chi x : real_line_metric R)).
  move=> x; exact: (continuous_comp (continuous_comp (hForm x) (hLinear (sv chi x)))
    (@scalar_norm_real_identity_continuous R (weight chi x))).
split.
- exact: (@map_slice_borel_total_measurable R M (real_line_metric R) Leb hLeb
    (@euclidean_distribution_measure_borel R n) _ (continuous_borel_function hScalar)).
move=> K hK.
have [a [ha hA]] := @norm_class_zero_compact_bounded R X A N AN hN hAN U K
  (sv chi) hK (fun _ _=>Logic.I) hClass.
exists a; split; first exact: ltW ha.
move=> x hx; rewrite -(@current_zero_form_coefficient_norm R h2 n).
exact: hA x hx.
Qed.

(** Source for [current_kronecker_weighted_density]:
    the scalar contraction of a Lebesgue current has the
    pointwise weighted density. This is the degree-zero
    contraction of Federer 4.1.7, p. 356, applied to the
    compact summable density in 4.1.18, p. 375. Use the
    measurable product rules of 2.3.2(4)–(5), pp. 73–74,
    and the integrability comparison of 2.4.4(5), p. 82. *)
Lemma current_kronecker_weighted_density (chi : S) (Q : C) (xi : WA) :
  density (field_value xi) Q ->
  exists eta : WA, (forall x, field_value eta x = weight chi x *: field_value xi x) /\
    density (field_value eta) (Cut chi Q).
Proof.
move=> hXi.
have [hChi hBound] := current_kronecker_smooth_weight_data chi.
have [K [hK hOff]] := @compact_summable_field_compact R M V VN hVN Leb hLeb xi.
have [a [ha hCap]] := hBound K hK.
have hSep := @current_multivector_mass_separable R h2 n n.
pose g x := (weight chi x *: field_value xi x : real_norm_metric_space hVN).
have hG := @measurable_scalar_vector_product R M V VN hVN Leb hLeb
  (fun x => weight chi x) (field_value xi) hSep hChi
  (@compact_summable_field_measurable R M V VN hVN Leb hLeb xi).1.
have hOffG x : ~K x -> g x = 0.
  by move=> hx; rewrite /g (hOff x hx) scaler0.
have hGN := @total_vector_norm_integrand_measurable R M V VN hVN Leb hLeb g hG.
pose b := @compact_summable_field_size R M V VN hVN Leb hLeb xi.
have hMajorant := @real_total_integral_scale R M Leb hLeb (fun x => VN (field_value xi x))
  b a (@compact_summable_field_size_integral R M V VN hVN Leb hLeb xi).
have hDom x : `|VN (g x)|<=a*VN (field_value xi x).
  rewrite (ger0_norm (real_seminorm_nonnegative hVN.1 _)).
  case: (pselect (K x))=> hx.
  - rewrite /g (real_seminorm_scale hVN.1).
    exact: (ler_wpM2r (real_seminorm_nonnegative hVN.1 _) (hCap x hx)).
  by rewrite (hOffG x hx) (hOff x hx) (real_seminorm_zero hVN.1) mulr0 lexx.
have [b' [hNorm _]] := @real_total_dominated_integral R M Leb hLeb
  (fun x=>VN (g x)) (fun x=>a*VN (field_value xi x)) (a*b) hGN hMajorant hDom.
have hL := @total_vector_lone_from_norm_integral R M V VN hVN Leb hLeb g b' hSep hG hNorm.
have [eta [hEta _]] := @compact_summable_partial_field_representative R M V VN hVN Leb hLeb
  (partial_function_total g) hL.2.1 hL.2.2.1 K hK
  (fun x y (e : g x = y) hx => eq_trans (esym e) (hOffG x hx)).
have eEta x : field_value eta x = g x := hEta x (g x) erefl.
exists eta; split; first exact eEta.
move=> psi.
rewrite current_contraction_evaluation.
have hI := hXi (@current_test_form_product R h2 n 0%N n U hU chi psi).
have ePair : (fun x => pairing (field_value xi x)
    (tv (@current_test_form_product R h2 n 0%N n U hU chi psi) x)) =
    (fun x => pairing (field_value eta x) (tv psi x)).
  apply: funext=> x.
  have eZero : sv chi x = @zero_form R X R^o (weight chi x) :=
    esym (@current_zero_form_coefficient_inverse R n (sv chi x)).
  rewrite (@current_test_form_product_values R h2 n 0%N n U hU chi psi x Logic.I)
    eZero original_zero_form_wedge_scalar eEta /g.
  by rewrite (bilZr (@pairing_bilinear R X R^o n)) (bilZl (@pairing_bilinear R X R^o n)).
by rewrite ePair in hI.
Qed.

(** Source for [current_kronecker_top_weighted_ball_action]:
    the weighted ball integral in Federer 4.3.20, p. 463.
    The neighbourhood where the original density equals c
    comes from 4.1.26, p. 384, and the original ball form
    and density action are from 4.3.1, pp. 435, 437. *)
Theorem current_kronecker_top_weighted_ball_action (Q : C) c :
  @is_flat_current R h2 n n U hU Q -> ~ spt (Q-c*:E) 0 ->
  exists delta : R, 0<delta /\ forall (chi : S) (r : R), 0<r -> r<delta ->
    exists I : R, is_measure_subset_integral Leb (Ball r) (real_total_integrand (weight chi)) I%:E /\
      @map_slice_top_action R h2 n (Cut chi Q) (ball_form r) = c*I.
Proof.
move=> hQ hOff.
have [xi hXi] := @map_slice_top_density_exists R h2 n Q hQ.
pose a z := @euclidean_top_scalar_coordinate R h2 n (field_value xi z).
have eField : field_value xi = (fun z => a z *: top).
  apply: funext=> z; exact: (@euclidean_top_scalar_reconstruction R h2 n (field_value xi z)).
have hField := @current_summable_density_locally_integrable R h2 n n Leb hLeb
  (@euclidean_distribution_measure_open R n) (field_value xi) _
  (@compact_summable_field_measurable R M V VN hVN Leb hLeb xi).1
  (@compact_summable_field_size_integral R M V VN hVN Leb hLeb xi).
have [W [hW [h0 [_ hGerm]]]] :=
  @current_agreement_near_point R h2 n n U hU Q (c*:E) 0 Logic.I hOff.
have hS := @current_support_difference_agreement R h2 n n U hU Q (c*:E) W hW hGerm.
have hXi' := hXi.
rewrite eField in hField hXi'.
have hAlmost := @top_density_open_almost_constant R h2 n a hField Q hXi' W hW c
  (fun z hz => (hS z hz).2).
have hAE := (@measure_almost_everywhere_on_implication R X Leb W _).1 hAlmost.
have [delta [hDelta hBall]] := @metric_open_contains_closed_ball R M W 0 hW h0.
exists delta; split; first exact hDelta.
move=> chi r hr hSmall.
have hBW : Ball r `<=` W := fun x hx => hBall x (le_trans hx (ltW hSmall)).
have [eta [eEta hEta]] := current_kronecker_weighted_density chi hXi.
have hAct := @map_slice_top_action_integral R h2 n (Cut chi Q) (ball_form r) eta
  (@map_slice_ball_form_baire R h2 n 0 r) hEta.
have hDual : pairing top volume = 1.
  have h := @euclidean_coordinate_products_dual R h2 n n (Lambda_top n) (Lambda_top n).
  by rewrite eqxx in h.
pose F x := if pselect (Ball r x) then weight chi x else 0.
have hEq : measure_almost_equal Leb
    (real_total_integrand (fun z => pairing (field_value eta z) (ball_form r z)))
    (real_total_integrand (fun z => c * F z)).
  apply: (measure_almost_everywhere_mono hLeb _ hAE)=> z hz.
  have ez : pairing (field_value eta z) (ball_form r z) = c * F z.
    rewrite eEta /F /map_slice_ball_form; case:pselect=> hzB.
    - rewrite eField /= !(bilZl (@pairing_bilinear R X R^o n)) hDual.
      change (weight chi z * (a z * 1) = c * weight chi z).
      by rewrite mulr1 (hz (hBW z hzB)) mulrC.
    by rewrite (bil0r (@pairing_bilinear R X R^o n)) mulr0.
  exists (c*F z)%:E; split; apply/real_total_integrand_graph; by rewrite ?ez.
have [hChi hBound] := current_kronecker_smooth_weight_data chi.
have [B [hB hBnd]] := hBound (Ball r) (@euclidean_norm_closed_ball_compact R n 0 r).
have hClosed := @metric_closed_ball_closed R M 0 r.
have hBM := @euclidean_distribution_measure_borel R n (Ball r) (closed_borel_set hClosed).
have hM := @measurable_total_cutoff R M (real_line_metric R) Leb hLeb (Ball r)
  (fun x=>weight chi x) 0 hBM hChi.
have hFM := @measurable_partial_real_embedding R M Leb hLeb _ hM.
pose indicator x := if pselect (Ball r x) then (1:R) else 0.
have hI : @is_characteristic_function R X (Ball r) indicator.
  constructor=> z hz; by rewrite /indicator; case:pselect.
have hV := @measure_characteristic_integral R M Leb hLeb (Ball r) indicator hI hBM.
rewrite (@map_slice_ball_volume R n 0 r (ltW hr)) in hV.
have hMaj := @real_total_integral_scale R M Leb hLeb indicator
  (@euclidean_unit_ball_volume R n * r^+n) B hV.
have hDom x : `|F x|<=B*indicator x.
  rewrite /F /indicator; case:pselect=> hx; first by rewrite mulr1; exact: hBnd x hx.
  by rewrite mulr0 normr0 lexx.
have [I [hF _]] := @real_total_dominated_integral R M Leb hLeb F
  (fun x=>B*indicator x) (B*(@euclidean_unit_ball_volume R n*r^+n)) hFM hMaj hDom.
exists I; split.
- apply: (@real_subset_integral_total R M Leb (Ball r) (weight chi) F I%:E _ _).2 hF.
  + by move=> x hx; rewrite /F; case:pselect.
  by move=> x hx; rewrite /F; case:pselect.
apply: EFin_inj.
exact: (measure_integral_unique (measure_integral_almost_equal hLeb hAct hEq)
  (@real_total_integral_scale R M Leb hLeb F I c hF)).
Qed.
End CurrentKroneckerWeightedTopAction.
