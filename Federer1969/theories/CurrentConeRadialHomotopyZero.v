(** Federer (1969), 4.3.14, p. 454. The homotopy chain has zero
    mass when its time velocity lies in the orientation plane. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormRegularity InnerNorm
  HilbertFormCompactness GradedComponents ExteriorAlgebra ExteriorPowers ExteriorGrading
  ExteriorHomogeneousProducts ModuleQuotient AssociatedSubspace ExteriorMapScaling ExteriorMaps InteriorOneDegree
  AlternatingForms AlternatingPairing PairingLinear CurrentSpaces CurrentDomain CurrentDilation
  CurrentAffineHomotopySealed CurrentHomotopyUP CurrentHomotopyCylinder CurrentHomotopyTimeVelocity
  CurrentHomotopyTransgressionCompactTests CurrentHomotopyTransgressionSealed CurrentHomotopyTransgressionVelocity
  CurrentDeformationChainSealed CurrentDeformationChainTestAction CurrentMapDifferential
  CurrentIntegrationCriterion CurrentDomainTransport CurrentEqualDomainTests CurrentEvaluation CurrentRadonSupport
  NormalisedCurrentSealed MultivectorDualSealed DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  SmoothTestSpaces SmoothTestEvaluation EuclideanOneCoordinate EuclideanBlockCoordinates
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureConullZeroIntegral SubsetIntegralAlmostZero
  MeasureIntegralUP MeasureIntegralUniqueness MeasureSubsetIntegral SummableRealFunctionUP RealSubsetIntegralGraph
  LebesgueScalarMeasure RealMetricBackground
  CurrentConeRadialOrientation CurrentConeRadialHomotopy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeRadialHomotopyZero.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation X p := (R_n R p).
Local Notation N p := (inner_norm (@euclidean_inner_productP R p)).
Local Notation U p := (@setT (X p)).
Local Notation hU p := (fun (x : X p) (_ : True) => norm_full_domain_interior (N p) x).
Local Notation C p := (@current_space R h2 n (U n) (hU n) p).
Local Notation A := (@setT R).
Local Notation F := (id : X n -> X n).
Local Notation G r := (@current_dilation_map R n r).
Local Notation H r := (@CurrentAffineHomotopy.value R n n F (G r)).
Local Notation hH r := (@current_cone_radial_homotopy_class R n r).
Local Notation Geo r := (hH r).1.
Local Notation hSource r := (@current_homotopy_source_open R n n A (U n) (U n) F (G r) (H r) (Geo r)).
Local Notation hTarget r := (@current_homotopy_target_open R n n A (U n) (U n) F (G r) (H r) (Geo r)).
Local Notation inc r := (smooth_test_inclusion (@current_smooth_space_laws R h2 n (U n) (hTarget r) (1+j)%N)).
Local Notation trans r := (@CurrentHomotopyTransgression.value R h2 n n j A (U n) (U n) F (G r) (H r) (hH r)).
Local Notation src r := (@current_smooth_value R h2 n (U n) (hSource r) j).
Local Notation dst r := (@current_smooth_value R h2 n (U n) (hTarget r) (1+j)%N).
Local Notation Udom := (current_domain R n (U n)).
Local Notation Rep := (@is_integration_representable_current R h2 n j (U n) (hU n)).
Local Notation B T hT := (@NormalisedCurrent.measure R h2 n j (U n) (hU n) T hT).
Local Notation Xi T hT := (@NormalisedCurrent.auxiliary_density R h2 n j (U n) (hU n) T hT).
Local Notation value d := (@current_value R h2 n (U n) (hU n) d).
Local Notation tv := (@current_test_value R h2 n (U n) (hU n) j).
Local Notation spt := (@current_support R h2 n (U n) (hU n) j).
Local Notation I := (`[0,1]%classic : set (real_line_metric R)).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation point t x := (@euclidean_block_join R 1 n (@euclidean_one_embed R t,x)).

(** Federer (1969), 4.3.14, p. 454, computes the exterior coefficient
    [ (r-1)(1-t+tr)^j x ∧ v ]. The orientation condition of 1.6.1,
    p. 23, makes it zero, so the transgression in 4.1.9, p. 363,
    integrates to zero. This also applies to degree zero when
    the current is supported at the origin. *)
Lemma current_cone_radial_homotopy_chain_zero r (hr : 0<r) (T : C j) (hT : Rep T) :
  measure_almost_everywhere (B T hT) [set x : Udom | FedererSimple.T (Xi T hT x) (set_val x)] ->
  @current_cone_radial_homotopy_chain R h2 n r hr j T = 0.
Proof.
move=> hTan.
apply: (@current_values_extensional R h2 n (1+j)%N (U n) (hU n))=> omega.
pose omegaRaw := @current_test_equal_domain R h2 n (1+j)%N (U n) (U n)
  (hU n) (hTarget r) (erefl _) omega.
pose P := @current_cone_radial_homotopy_input R h2 n r j T.
pose hP := @current_cone_radial_homotopy_proper R h2 n r hr j T.
have [alpha hAlpha] := @current_homotopy_test_replacement_exists R h2 n n j j
  A (U n) (U n) F (G r) (H r) (hH r) P hP omegaRaw.
pose beta := @current_test_equal_domain R h2 n j (U n) (U n) (hSource r) (hU n) (esym (erefl _)) alpha.
have hEq : value (1+j)%N (@current_cone_radial_homotopy_chain R h2 n r hr j T) omega = value j T beta.
  rewrite /current_cone_radial_homotopy_chain current_equal_domain_test_action_reverse.
  rewrite (Prop_irrelevance (esym (erefl (U n))) (erefl (U n))) -/omegaRaw.
  rewrite (@current_deformation_chain_test_action R h2 n n j A (U n) (U n)
    F (G r) (H r) (hH r) P hP omegaRaw alpha hAlpha).
  by rewrite /P /current_cone_radial_homotopy_input current_equal_domain_test_action_reverse.
rewrite hEq linear0 hom_zeroE.
have hBeta x : spt T x -> tv beta x = src r (trans r (inc r omegaRaw)) x.
  have [W [hW [hSupp [_ hAgree]]]] := hAlpha.
  rewrite /P /current_cone_radial_homotopy_input current_domain_transport_support in hSupp.
  by move=> hx; rewrite /beta current_test_equal_domain_values; exact: hAgree x (hSupp x hx).
pose mu := B T hT.
pose xi := Xi T hT.
have hRep := normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2 n j (U n) (hU n) T hT).
have hm := distribution_representation_measure hRep.
pose w := real_total_integrand (fun x : Udom=>pairing (xi x) (tv beta (set_val x))).
have hI : is_measure_integral mu w (value j T beta)%:E.
  have h := distribution_representation_action hRep beta.
  change (is_measure_integral mu (real_total_integrand (fun x : Udom =>
    @MultivectorDual.evaluation R (X n) j (xi x) (tv beta (set_val x)))) (value j T beta)%:E) in h.
  have e x := @MultivectorDual.laws R (X n) j (xi x) (tv beta (set_val x)).
  by rewrite (funext e) in h.
have hSupp := @current_radon_outside_support_null R h2 n j (U n) (hU n) T hT.
have hZero : is_measure_integral mu w 0%E.
  apply: (@measure_almost_zero_integral R Udom mu hm w).
  apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_and hm hSupp hTan)).
  move=> z [hz hPlane]; apply/real_total_integrand_graph; rewrite (hBeta _ hz).
  pose x := set_val z.
  pose v := xi z.
  pose psi := inc r omegaRaw.
  pose hTime := @current_homotopy_transgression_velocity_integral R h2 n n j A (U n) (U n)
    F (G r) (H r) (hH r) psi x Logic.I v.
  pose integrand t := pairing (exterior_product
    (exterior_first_inclusion (X n) (@current_homotopy_time_velocity R n n A (U n) (H r) t x))
    (exterior_power_map (hom_as_linear (@current_map_differential R n n (U n)
      (@current_homotopy_slice_map R n n (H r) t) x)) j v)) (dst r psi (H r (point t x))).
  have hAlg t : I t -> integrand t = 0.
    move=> _; rewrite /integrand current_cone_radial_homotopy_velocity current_cone_radial_homotopy_space_differential.
    pose a := 1-t+t*r.
    have he y : hom_as_linear (@current_dilation_hom R n a) y = a *: linear_id (X n) y.
      by rewrite hom_as_linearE -/(@current_dilation_map R n a y) current_dilation_mapE.
    rewrite (@exterior_power_map_scale R (X n) (X n) (linear_id (X n)) _ a he) exterior_power_map_identity.
    have hW : exterior_product (exterior_first_inclusion (X n) x) v = 0.
      apply: val_inj.
      change (component_val (exterior_product (exterior_first_inclusion (X n) x) v) =
        component_val (0 : exterior_power (X n) (1+j)%N)).
      by rewrite exterior_productE first_inclusion_val linear0
        ((@FedererSimple.associated_left R (X n) j v x).1 hPlane).
    by rewrite linearZ (bilZl (@exterior_product_bilinear R (X n) 1 j))
      (bilZr (@exterior_product_bilinear R (X n) 1 j)) hW !scaler0
      (bil0l (@pairing_bilinear R (X n) R^o (1+j)%N)).
  have hTimeZero : is_measure_subset_integral Leb I (real_total_integrand integrand) 0%E.
    apply: (@subset_integral_almost_zero R (real_line_metric R) Leb
      (@lebesgue_scalar_is_measure R) I (real_total_integrand integrand)).
    apply/measure_almost_everywhere_on_implication.
    apply: (measure_almost_everywhere_mono (@lebesgue_scalar_is_measure R) _
      (measure_almost_everywhere_true (@lebesgue_scalar_is_measure R))).
    by move=> t _ ht; apply/real_total_integrand_graph; rewrite hAlg.
  exact: measure_integral_unique hTime hTimeZero.
exact: EFin_inj (measure_integral_unique hI hZero).
Qed.
End CurrentConeRadialHomotopyZero.
