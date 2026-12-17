(** Federer (1969), 4.3.14, p. 454. A rectifiable radial cap has
    no mass on its outer sphere, so the open ball cut retains the cap. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormBoundedLinearTopology NormRegularity InnerNorm InnerMetric
  HilbertFormCompactness InnerNormalization MetricClosedBalls EuclideanNormClosedBalls EuclideanSphereMeasurable
  EuclideanDistributionMeasureContext EuclideanOneCoordinate
  ExteriorPowers ExteriorGrading ExteriorHomogeneousProducts ExteriorNormNaturality ExteriorDegreeOneNorm ExteriorMaps
  AlternatingForms AlternatingDual AlternatingPairing AlternatingSum AlternatingZero ScalarCoefficients
  ZeroFormScalarProduct PairingLinear
  CurrentSpaces CurrentDomain CurrentEvaluation CurrentCoefficientNorms CurrentSupportGeometry CurrentWholeSupportClosed
  CurrentContraction CurrentTestFormProduct
  CurrentDilation CurrentOpenIdentitySmooth CurrentMapDifferential
  CurrentIntegrationCriterion CurrentMassBasic CurrentMassFiniteAlgebra CurrentMassRepresentation
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  CurrentMeasurableRestriction CurrentMeasurableRestrictionVariation CurrentSlicesUP
  FlatBoxRigidityBoundaryMass CurrentSliceCutoff
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  NuRepresentativePlaneRestriction NormalTopCoefficient
  CurrentPushforwardSealed CurrentPushforwardUP CurrentCompactMapProper CurrentFlatSmoothPushforward
  CurrentLipschitzPushforwardSmooth CurrentFlatLipschitzSupportAgreement FlatCurrentsUP
  MapSliceSmoothLimit SmoothFormPullbackUP SmoothFormPullbackSealed SmoothTestSpaces SmoothTestEvaluation
  SmoothCompactSet SmoothCutoffReplacement SmoothCompactCutoffUP SmoothCompactShrinkingCutoffs
  SmoothFunctionSupport CompactSupportFunctionUP MeasureUP MeasureBasic MeasureRestriction MeasurePushforward TopologicalBorel
  IsotropyGroupTopology
  CharacteristicFunctionUP CharacteristicFunctionSealed ExtendedIncreasingLimitSupremum RealScalarOrderLimits
  CurrentConeRadialProduct CurrentConeRadialCaps CurrentConeRadialSphereProjection CurrentConeRadialUnitCapAction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeRadialSphereCut.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation XT := (real_norm_metric_space hN).
Local Notation IT := (inner_metric_space ip).
Local Notation d := (1+k)%N.
Local Notation U := (@setT X).
Local Notation hU := (fun (x : X) (_ : True) => norm_full_domain_interior N x).
Local Notation UT := (current_domain R n U).
Local Notation C j := (@current_space R h2 n U hU j).
Local Notation spt j := (@current_support R h2 n U hU j).
Local Notation Rep := (@is_integration_representable_current R h2 n d U hU).
Local Notation Rect := (@is_rectifiable_current R h2 n U hU d).
Local Notation DT j := (@current_test_space R h2 n U hU j).
Local Notation cv j := (@current_value R h2 n U hU j).
Local Notation tv j := (@current_test_value R h2 n U hU j).
Local Notation ES j := (@current_smooth_space R h2 n U hU j).
Local Notation ev j := (@current_smooth_value R h2 n U hU j).
Local Notation hE j := (@current_smooth_space_laws R h2 n U hU j).
Local Notation inc j := (smooth_test_inclusion (hE j)).
Local Notation M j := (@current_form_comass R h2 n j).
Local Notation hM j := (@current_form_comass_real_norm R h2 n j).
Local Notation im := (fun (_ : X) (_ : True) => (Logic.I : True)).
Local Notation S := [set x : XT | N x = 1].
Local Notation B T hT := (@NormalisedCurrent.measure R h2 n d U hU T hT).
Local Notation cut T hT Z hZ := (@current_measurable_restriction R h2 n d U hU T hT Z hZ).
Local Notation Gamma T hT := (@CurrentOpenAmbientVariation.value R h2 n d U hU T hT).

Local Lemma current_cone_unit_sphere_closed : @closed XT S.
Proof.
exact: (@continuous_closedP XT IT (fun x : XT => (x : IT))).1
  (@euclidean_distribution_norm_to_inner R n) _ (@euclidean_norm_sphere_closed R n 1).
Qed.

Local Lemma current_cone_unit_sphere_compact : @compact XT S.
Proof.
apply: (@subclosed_compact XT S (@metric_closed_ball R XT 0 1) current_cone_unit_sphere_closed
  (@euclidean_norm_closed_ball_compact R n 0 1))=> x hx.
change (N x = 1) in hx.
rewrite euclidean_norm_closed_ballE.
change (N (x-(0 : X)) <= (1 : R)).
by rewrite subr0 hx.
Qed.

Local Lemma current_cone_closed_restriction_rectifiable (H : set XT) (hH : @closed XT H)
    (hO : forall x, U x -> norm_domain_interior N U x)
    (T : @current_space R h2 n U hO d)
    (hT : @is_integration_representable_current R h2 n d U hO T)
    (hh : measure_measurable (@NormalisedCurrent.measure R h2 n d U hO T hT) (set_val @^-1` H)) :
  @is_rectifiable_current R h2 n U hO d T ->
  @is_rectifiable_current R h2 n U hO d
    (@current_measurable_restriction R h2 n d U hO T hT (set_val @^-1` H) hh).
Proof.
have eO : hO=@normal_top_base_interior R n := Prop_irrelevance _ _.
subst hO.
rewrite (Prop_irrelevance hh (@nu_closed_restriction_measurable R h2 n d T hT H hH)).
exact: (@nu_closed_restriction_rectifiable R h2 n d T hT H hH).
Qed.

Variable Q : C k.
Hypothesis hQ : spt k Q `<=` S.
Hypothesis hQc : @compact XT (spt k Q).
Local Notation Cap := (@current_cone_radial_cap R h2 n k Q hQ 1 (@ltr01 R)).
Local Notation Z := (@set_val XT U @^-1` S : set UT).

Local Lemma current_cone_cap_sphere_measurable (hCap : Rep Cap) : measure_measurable (B Cap hCap) Z.
Proof.
apply: (@current_slice_borel_set_measurable R h2 n U hU d Cap hCap Z).
apply: closed_borel_set.
exact: (@continuous_closedP UT XT set_val).1 (@set_type_val_continuous XT U)
  S current_cone_unit_sphere_closed.
Qed.

(** Federer (1969), 4.3.14, p. 454. On a neighbourhood of the unit
    sphere, the projection [x↦x/|x|] kills the velocity of the
    radial homotopy. The test pullbacks of this projection have
    zero unit-cap action after a cutoff supported in that
    neighbourhood. The shrinking cutoffs implementing 4.1.7,
    pp. 356–358, converge on the sphere restriction. The projection
    agrees with the identity on that restriction's support, hence
    its pushforward fixes this rectifiable current by 4.1.15, p. 372. *)
Lemma current_cone_radial_unit_cap_sphere_zero (hRect : Rect Cap) (hCap : Rep Cap) :
  cut Cap hCap Z (current_cone_cap_sphere_measurable hCap) = 0.
Proof.
pose hZ := current_cone_cap_sphere_measurable hCap.
pose T := cut Cap hCap Z hZ.
have hRectT := @current_cone_closed_restriction_rectifiable S current_cone_unit_sphere_closed
  hU Cap hCap hZ hRect.
have hFlat := (rectifiable_current_is_flat_finite_mass hRectT).1.
have hSpt : spt d T `<=` S.
  apply: (@flat_box_restriction_support_closed R h2 n d U hU Cap hCap Z hZ S
    current_cone_unit_sphere_closed).
  by move=> x hx.
have hOff x : S x -> x!=0.
  move=> hx; have h1 : N x = 1 := hx.
  apply/eqP=> e.
  move: h1; rewrite e inner_norm0=> /eqP.
  by rewrite eq_sym oner_eq0.
have [G [W [hG [hW [hSW [hWP hGV]]]]]] := @current_cone_radial_normalize_smooth_replacement R n
  S current_cone_unit_sphere_compact hOff.
pose Id := (id : X -> X).
pose hId := @current_open_identity_smooth R n U hU.
pose hGLip := @map_slice_smooth_local_lipschitz R n n U G hG.
pose hILip := @map_slice_smooth_local_lipschitz R n n U Id hId.
have hTc : @compact XT (spt d T).
  exact: (@subclosed_compact XT _ S (@current_whole_support_closed R h2 n d hU T)
    current_cone_unit_sphere_compact hSpt).
pose hPG := @current_compact_map_proper R h2 n n d U U hU T G im
  (norm_class_continuous (hG 0%N)) hTc.
pose hPI := @current_compact_map_proper R h2 n n d U U hU T Id im
  (norm_class_continuous (hId 0%N)) hTc.
pose Image := @CurrentPushforward.value R h2 n n d U U hU hU T G im hG hPG.
have hIdG x : spt d T x -> G x = Id x.
  move=> hx; have hx1 : N x = 1 := hSpt x hx.
  by rewrite (hGV x (hSW x hx1)) /Id /id /inner_normalize hx1 invr1 scale1r.
have ePush := @current_flat_lipschitz_support_agreement R h2 n n d U U hU hU
  G Id im im hGLip hILip T hFlat hIdG.
rewrite (@current_flat_lipschitz_pushforward_smooth R h2 n n d U U hU hU
    G im hGLip T hFlat hG hPG)
  (@current_flat_lipschitz_pushforward_smooth R h2 n n d U U hU hU
    Id im hILip T hFlat hId hPI)
  (@current_support_proper_identity_pushforward R h2 n d U hU im hId T hPI) in ePush.
change (Image=T) in ePush.
pose K := @Build_smooth_compact_set R X N hN U S (fun _ _ => Logic.I) current_cone_unit_sphere_compact.
pose Replace := @smooth_cutoff_replacement R X (A_m X R^o d) N (M d) hN (hM d)
  n (@coordinate_basis R n) (@coordinate_basisP R n) U hU (ES d) (ev d) (hE d) K.
have [W' [hW' [hSW' [hW'U hReplace]]]] :=
  @smooth_cutoff_replacement_agrees_near_compact R X (A_m X R^o d) N (M d) hN (hM d)
    n (@coordinate_basis R n) (@coordinate_basisP R n) U hU (ES d) (ev d) (hE d) K.
pose V := W `&` W'.
have hV := openI hW hW'.
have hSV x : S x -> V x by move=> hx; split; [exact: hSW x hx | exact: hSW' x hx].
have hVi x : V x -> norm_domain_interior N V x.
  move=> hx; exact: (@norm_domain_interior_neighbourhood R X N hN V x).2
    (open_nbhs_nbhs (conj hV hx)).
pose KV := @Build_smooth_compact_set R X N hN V S hSV current_cone_unit_sphere_compact.
have [chi [hChi [hRange hEventually]]] := @smooth_compact_shrinking_cutoffs_exists R X N hN
  n (@coordinate_basis R n) (@coordinate_basisP R n) V hVi KV.
have hSequence (z : UT) (e : R) : 0<e -> exists N0 : nat, forall i, (N0<=i)%N ->
    `|chi i (set_val z) - @CharacteristicFunction.value R UT Z z| < e.
  move=> he.
  have hC := @CharacteristicFunction.laws R UT Z.
  case: (pselect (Z z))=> hz.
  - exists 0%N=> i _.
    have [Vl [_ [hVl hOne]]] := smooth_cutoff_neighbourhood_plateau (hChi i).
    by rewrite (characteristic_on_set hC hz) (hOne _ (hVl _ hz)) subrr normr0.
  have [N0 hN0] := hEventually (set_val z) hz.
  exists N0=> i hi.
  by rewrite (characteristic_off_set hC hz) (hN0 i hi) subrr normr0.
have [gamma [hGamma hLimit]] := @current_slice_smooth_coefficient_restriction_limit R h2 n d
  U hU Cap hCap Z hZ chi (fun i=>smooth_cutoff_class (hChi i)) hRange hSequence.
apply: (@current_values_extensional R h2 n d U hU)=> phi.
pose Pd := @SmoothFormPullback.operator R h2 n n d U U hU hU G im hG.
pose Theta := Replace (Pd (inc d phi)).
have hTheta : @is_current_pullback_test_replacement R h2 n n d U U hU hU T G im hG phi Theta.
  exists W'; split; first exact hW'.
  split; first by move=> x hx; exact: hSW' x (hSpt x hx).
  split; first exact hW'U.
  exact: (hReplace (Pd (inc d phi))).
have hVal := @CurrentPushforward.laws R h2 n n d U U hU hU T G im hG hPG phi Theta hTheta.
change (cv d Image phi = cv d T Theta) in hVal.
have hOffChi i x : ~ V x -> chi i x=0.
  move=> hx; apply: (@real_function_zero_off_support R XT (chi i) x).
  move=> h; exact: hx ((smooth_cutoff_support_in_domain (hChi i)) x h).
have hZero i : cv d (@current_contraction R h2 n 0 d U hU (gamma i) Cap) Theta = 0.
  rewrite current_contraction_evaluation.
  apply: (@current_cone_radial_unit_cap_annihilating_action R h2 n k Q hQ hQc)=> t x v _.
  pose z := t *: x.
  rewrite (@current_test_form_product_values R h2 n 0 d U hU (gamma i) Theta z Logic.I)
    (hGamma i z Logic.I) original_zero_form_wedge_scalar.
  case: (pselect (V z))=> hz.
  - have hNZ : z!=0 := hWP _ hz.1.
    have ht : t!=0 by apply/eqP=> e; rewrite /z e scale0r eqxx in hNZ.
    have hDG := @current_cone_radial_normalize_differential_zero R n G W hG hW hGV z hz.1.
    pose D := @current_map_differential R n n U G z.
    change (D z = 0) in hDG.
    have hxE : x=t^-1 *: z by rewrite /z scalerA mulVf // scale1r.
    have hDx : D x = 0.
      by rewrite (congr1 (fun y : X=>D y) hxE) (Bilinear.linZ (hom_linear D)) hDG scaler0.
    have hBase := @smooth_form_pullback_values R n n d U U (ES d) (ES d) (ev d) (ev d)
      G Pd (@SmoothFormPullback.laws R h2 n n d U U hU hU G im hG)
      (inc d phi) z D Logic.I (@current_map_differential_actual R n n U G hG z Logic.I).
    have hThetaAt : tv d Theta z = ev d (Pd (inc d phi)) z := hReplace _ _ hz.2.
    rewrite hThetaAt hBase -pairing_rightE linearZ pairing_rightE
      A_m_dual_pairing exterior_power_map_product exterior_map_first_inclusion
      hom_as_linearE hDx linear0 (bil0l (@exterior_product_bilinear R X 1 k)).
    rewrite -pairing_leftE linear0.
    change (chi i z * (0 : R) = 0).
    exact: mulr0.
  by rewrite (hOffChi i z hz) scale0r -pairing_rightE linear0.
have eLim : cv d T Theta = 0.
  have h := hLimit Theta.
  have eSeq : (fun i => (cv d (@current_contraction R h2 n 0 d U hU (gamma i) Cap) Theta)%:E) =
      (fun _ => 0%E).
    by apply: funext=> i; rewrite hZero.
  rewrite eSeq in h.
  exact: EFin_inj (extended_order_limit_unique h (real_constant_order_limit (0:R))).
change (cv d T phi = cv d (0 : C d) phi).
by rewrite -ePush hVal eLim linear0 hom_zeroE.
Qed.

(** Federer (1969), 4.1.7, p. 358, the variation of the
    restriction is the restriction of the variation. The exact
    unit sphere in 4.3.14, p. 454, is therefore a null set. *)
Lemma current_cone_radial_unit_cap_sphere_null (hRect : Rect Cap) (hCap : Rep Cap) :
  Gamma Cap hCap S = 0%E.
Proof.
pose hZ := current_cone_cap_sphere_measurable hCap.
have hMass := @current_measurable_restriction_mass R h2 n d U hU Cap hCap Z hZ.
have eT := @current_cone_radial_unit_cap_sphere_zero hRect hCap.
rewrite eT current_mass_zero in hMass.
by rewrite current_open_ambient_variation_actual /measure_pushforward -hMass.
Qed.
End CurrentConeRadialSphereCut.
