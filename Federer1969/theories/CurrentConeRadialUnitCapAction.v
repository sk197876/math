(** Federer (1969), 4.3.14, p. 454. The original compact cone
    homotopy evaluates the unit cap also for distributional data Q. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormRegularity InnerNorm
  HilbertFormCompactness ExteriorPowers ExteriorGrading ExteriorHomogeneousProducts ExteriorMaps
  AlternatingForms AlternatingSum AlternatingZero AlternatingPairing PairingLinear
  EuclideanOneCoordinate EuclideanBlockCoordinates EuclideanCartesianMap
  CurrentSpaces CurrentDomainTransport CurrentEqualDomainTests CurrentMapDifferential
  CurrentCartesianDomain CurrentCartesianProductSealed CurrentCartesianCompactCurrents
  CurrentAmbientCartesianProduct CurrentProperSupport CurrentPushforwardDataIndependence
  CurrentCompactPushforwardAlgebra CurrentCompactMapDomainTransport
  CurrentConeHomotopyUP CurrentConeHomotopySealed CurrentConeHomotopyClass CurrentJoinDomain CurrentJoinSourceCompact
  CurrentHomotopyUP CurrentHomotopyCylinder CurrentHomotopyDomain CurrentHomotopyTimeSegment SliceTimeProducts
  CurrentHomotopyCompactCylinder CurrentHomotopyTransgressionSealed CurrentHomotopyTransgressionVelocity
  CurrentHomotopyTimeVelocity CurrentHomotopyTestReplacementUP
  CurrentDeformationChainSealed CurrentDeformationChainPushforward CurrentDeformationChainTestAction
  CurrentAffineHomotopyDifferential CurrentDegreeTransport
  OrientedSegmentCurrentSealed CurrentSegmentMapUP ScalarSegmentCoordinateValues
  CurrentDilation SmoothTestSpaces SmoothTestEvaluation
  MeasureUP MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUniqueness SubsetIntegralAlmostZero
  SummableRealFunctionUP RealSubsetIntegralGraph RealSubsetIntegralAgreement RealMetricBackground
  LebesgueScalarMeasure
  CurrentConeRadialProduct CurrentConeRadialTimeCap CurrentConeRadialCaps.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeRadialUnitCapAction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X p := (R_n R p).
Local Notation N p := (inner_norm (@euclidean_inner_productP R p)).
Local Notation hN p := (inner_norm_real_norm (@euclidean_inner_productP R p)).
Local Notation XT p := (real_norm_metric_space (hN p)).
Local Notation U p := (@setT (X p)).
Local Notation hU p := (fun (x : X p) (_ : True) => norm_full_domain_interior (N p) x).
Local Notation C p j := (@current_space R h2 p (U p) (hU p) j).
Local Notation spt p j := (@current_support R h2 p (U p) (hU p) j).
Local Notation cv p j := (@current_value R h2 p (U p) (hU p) j).
Local Notation tv p j := (@current_test_value R h2 p (U p) (hU p) j).
Local Notation DT p j := (@current_test_space R h2 p (U p) (hU p) j).
Local Notation m := (1+n)%N.
Local Notation d := (1+k)%N.
Local Notation A := (@setT R).
Local Notation F := (fun _ : X n => (0 : X n)).
Local Notation G := (id : X n -> X n).
Local Notation H := (@current_cone_radial_map R n).
Local Definition current_cone_unit_cap_homotopy :
  @is_smooth_current_homotopy R n n A (U n) (U n) F G H :=
  @current_cone_ambient_homotopy R n (0 : X n) (U n) (hU n).
Local Notation hH := current_cone_unit_cap_homotopy.
Local Notation hHS := (@current_cone_radial_map_smooth R n).
Local Notation Fgeo := hH.1.
Local Notation hSource := (@current_homotopy_source_open R n n A (U n) (U n) F G H Fgeo).
Local Notation hTarget := (@current_homotopy_target_open R n n A (U n) (U n) F G H Fgeo).
Local Notation Seg := (@current_cone_time_cap R h2 1).
Local Notation S := [set x : X n | N n x = 1].
Local Notation im := (fun (_ : X m) (_ : True) => (Logic.I : True)).
Local Notation Htime := (@current_homotopy_time_domain R A).
Local Notation HtimeI := (@current_homotopy_parameter_interval R n n A (U n) (U n) F G H Fgeo).
Local Notation hHtime := (@current_homotopy_time_domain_open R A HtimeI).
Local Notation AU := (@current_homotopy_product_domain R n A (U n)).
Local Notation hAU := (@current_cartesian_domain_open R 1 n Htime (U n) hHtime hSource).
Local Notation HrIm := (@current_homotopy_image R n n A (U n) (U n) F G H Fgeo).
Local Notation Time := (@current_homotopy_time_segment R A HtimeI h2).
Local Notation hTime := (@current_cone_time_cap_compact R h2 1).
Local Notation Interval := (`[0,1]%classic : set (real_line_metric R)).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation Trans := (@CurrentHomotopyTransgression.value R h2 n n k A (U n) (U n) F G H hH).
Local Notation ev j := (@current_smooth_value R h2 n (U n) hTarget j).
Local Notation sourceEv := (@current_smooth_value R h2 n (U n) hSource k).
Local Notation rawInc := (smooth_test_inclusion (@current_smooth_space_laws R h2 n (U n) hTarget d)).

Variable Q : C n k.
Hypothesis hQ : spt n k Q `<=` S.
Hypothesis hQc : @compact (XT n) (spt n k Q).
Local Notation Cap := (@current_cone_radial_cap R h2 n k Q hQ 1 (@ltr01 R)).
Local Notation Qraw := (@current_domain_transport R h2 n (U n) (hU n) (U n) (erefl _) hSource k Q).
Local Notation Out := (@current_domain_transport R h2 n (U n) hTarget (U n) (erefl _) (hU n) d).
Local Lemma current_cone_unit_cap_raw_support :
  @compact (XT n) (@current_support R h2 n (U n) hSource k Qraw).
Proof. by rewrite current_domain_transport_support. Qed.
Local Notation hp := (@current_homotopy_compact_support_proper R h2 n n k
  A (U n) (U n) F G H hH Qraw current_cone_unit_cap_raw_support).
Local Notation Chain := (@CurrentDeformationChain.value R h2 n n k A (U n) (U n) F G H hH Qraw hp).
Local Notation Praw := (@CartesianCurrentProduct.value R h2 1 n 1 k Htime (U n) hHtime hSource Time Qraw).
Local Notation Prod := (@current_ambient_cartesian_product R h2 1 n 1 k Seg Q).
Local Notation hProd := (@current_ambient_cartesian_product_compact R h2 1 n 1 k Seg Q hTime hQc).

(** Federer (1969), 4.3.14, p. 454, identifies the cap with
    [h#([0,1]×Q)], also the original compact deformation chain
    of 4.1.9, p. 363. The fields below use that chain's exact
    integration in the time direction. *)
Local Lemma current_cone_radial_unit_cap_chain : Cap = Out Chain.
Proof.
have hMove : forall (hT : forall x, U 1 x -> norm_domain_interior (N 1) (U 1) x)
    (hX : forall x, U n x -> norm_domain_interior (N n) (U n) x)
    (hs : @is_current_segment_domain R 1 (U 1) (euclidean_one_embed 0) (euclidean_one_embed 1)),
    let St := @OrientedSegmentCurrent.value R h2 1 (U 1) hT (euclidean_one_embed 0) (euclidean_one_embed 1) hs in
    let hDom := @current_cartesian_domain_open R 1 n (U 1) (U n) hT hX in
    let Qx := @current_domain_transport R h2 n (U n) (hU n) (U n) (erefl _) hX k Q in
    @current_domain_transport R h2 m AU hDom (U m) (@current_cartesian_full_domain R 1 n) (hU m) d
      (@CartesianCurrentProduct.value R h2 1 n 1 k (U 1) (U n) hT hX St Qx) = Prod.
  move=> hT hX hs St hd Qx.
  have eT : hT=hU 1 := Prop_irrelevance _ _.
  have eX : hX=hU n := Prop_irrelevance _ _.
  have eS : hs=@scalar_segment_full_domain R 0 1 := Prop_irrelevance _ _.
  subst hT; subst hX; subst hs.
  by rewrite /Qx current_domain_transport_refl.
have eP := hMove hHtime hSource (@current_homotopy_time_segment_domain R A HtimeI).
pose Tr := @current_domain_transport R h2 m AU hAU (U m)
  (@current_cartesian_full_domain R 1 n) (hU m) d.
change (Tr Praw=Prod) in eP.
have hR : @compact (XT m) (@current_support R h2 m AU hAU d Praw).
  have e := @current_domain_transport_support R h2 m AU hAU (U m)
    (@current_cartesian_full_domain R 1 n) (hU m) d Praw.
  rewrite -e eP.
  exact: hProd.
have hP : @compact (XT m) (spt m d (Tr Praw)) by rewrite eP; exact: hProd.
have hD := @current_compact_map_domain_transport R h2 m n AU (U m) (U n) (U n)
  hAU (hU m) hTarget (hU n) (@current_cartesian_full_domain R 1 n) (erefl _)
  H HrIm im hH.2 hHS d Praw hR hP.
pose hCap := @current_cone_radial_cartesian_proper R h2 n k Seg Q
  (@current_cone_time_cap_nonnegative R h2 1 (@ltr01 R)) hQ.
have hLeft := @current_compact_map_pushforward_congruence R h2 m n (U m) (U n) (hU m) (hU n)
  H im hHS d (Tr Praw) Prod hP hProd eP.
have hCapE : Cap = @current_compact_map_pushforward R h2 m n (U m) (U n) (hU m) (hU n)
    H im hHS d Prod hProd.
  exact: (@current_pushforward_data_independent R h2 m n d (U m) (U n) (hU m) (hU n)
    Prod H im im hHS hHS hCap _).
rewrite hCapE -hLeft hD current_deformation_chain_pushforward.
congr (Out _).
exact: current_pushforward_data_independent.
Qed.

(** Federer (1969), 4.1.9, p. 363, and 4.1.10, p. 364.
    A form annihilating the radial time coefficient on every
    path through the origin has zero action on the cap of
    4.3.14, p. 454, even for an arbitrary compact distribution Q. *)
Lemma current_cone_radial_unit_cap_annihilating_action (phi : DT n d) :
  (forall (t : R) (x : X n) (v : exterior_power (X n) k), Interval t ->
    pairing (exterior_product (exterior_first_inclusion (X n) x)
      (exterior_power_map (hom_as_linear (@current_dilation_hom R n t)) k v))
      (tv n d phi (t*:x)) = 0) ->
  cv n d Cap phi = 0.
Proof.
move=> hZero.
pose phiRaw := @current_test_equal_domain R h2 n d (U n) (U n)
  (hU n) hTarget (esym (erefl _)) phi.
have hPhi x : ev d (rawInc phiRaw) x = tv n d phi x.
  change (@current_test_value R h2 n (U n) hTarget d phiRaw x = tv n d phi x).
  by rewrite /phiRaw current_test_equal_domain_values.
have hVal x : sourceEv (Trans (rawInc phiRaw)) x = 0.
  apply: pairing_ext=> v.
  have hI := @current_homotopy_transgression_velocity_integral R h2 n n k A (U n) (U n)
    F G H hH (rawInc phiRaw) x Logic.I v.
  have hAff t y : A t -> U n y -> @current_homotopy_slice_map R n n H t y =
      (1-t) *: F y + t *: G y.
    by move=> _ _; exact: CurrentConeHomotopy.laws.
  have hVel t : @current_homotopy_time_velocity R n n A (U n) H t x = x.
    have h := @current_affine_homotopy_time_velocity R n n A (U n) (U n)
      F G H hH hAff t x Logic.I Logic.I.
    change (@current_homotopy_time_velocity R n n A (U n) H t x = x-0) in h.
    by rewrite subr0 in h.
  have hSlice t : @current_homotopy_slice_map R n n H t = @current_dilation_map R n t.
    by apply: funext=> y; rewrite (hAff t y Logic.I Logic.I) /F /G /id scaler0 add0r current_dilation_mapE.
  have hP (t : R) : H (euclidean_block_join (euclidean_one_embed t,x)) = t *: x.
    by rewrite /current_cone_radial_map CurrentConeHomotopy.laws scaler0 add0r.
  have hI0 : is_measure_subset_integral Leb Interval
      (real_total_integrand (fun _ => 0))
      (pairing v (sourceEv (Trans (rawInc phiRaw)) x))%:E.
    apply: (real_subset_integral_agreement _ hI)=> t ht.
    by rewrite hVel hSlice current_dilation_differential hP hPhi hZero.
  have h0 : is_measure_subset_integral Leb Interval (real_total_integrand (fun _=>0)) 0%E.
    apply: (@subset_integral_almost_zero R (real_line_metric R) Leb
      (@lebesgue_scalar_is_measure R) Interval (real_total_integrand (fun _=>0))).
    apply/measure_almost_everywhere_on_implication.
    apply: (measure_almost_everywhere_mono (@lebesgue_scalar_is_measure R) _
      (measure_almost_everywhere_true (@lebesgue_scalar_is_measure R))).
    by move=> t _ ht; apply/real_total_integrand_graph.
  rewrite -[RHS]pairing_rightE linear0.
  exact: EFin_inj (measure_integral_unique hI0 h0).
pose zero := (0 : @current_test_space R h2 n (U n) hSource k).
have hReplace : @is_current_homotopy_test_replacement R h2 n n k k A (U n) (U n) F G H hH
    Qraw (rawInc phiRaw) zero.
  exists (U n); split; first exact: openT.
  split; first by [].
  split; first by [].
  move=> x _; rewrite hVal.
  change (smooth_test_values_hom (@current_smooth_space_laws R h2 n (U n) hSource k)
    zero x = 0).
  by rewrite /zero linear0.
rewrite current_cone_radial_unit_cap_chain current_equal_domain_test_action_reverse -/phiRaw.
rewrite (@current_deformation_chain_test_action R h2 n n k A (U n) (U n) F G H hH Qraw hp phiRaw zero hReplace).
by rewrite /zero linear0.
Qed.
End CurrentConeRadialUnitCapAction.
