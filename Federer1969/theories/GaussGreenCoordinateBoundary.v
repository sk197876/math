(** Federer (1969), 5.2.8(1), p. 544: coordinate integration by
    parts follows from the Gauss–Green current of 4.1.31, p. 391,
    and the duality/divergence sign of 4.1.33, p. 394. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom Bilinear BoundedHom HomogeneousHom GradedComponents
  GrassmannAbbreviations FiniteCoordinates RealNormUP
  NormDifferentialUP NormOpenDomainLaws NormClassOneUP NormMetric InnerNorm
  HilbertFormCompactness EuclideanInnerProduct EuclideanCoordinateForms ExteriorAlgebra
  ExteriorGrading ExteriorPowers SimpleZeroDegree FiniteExteriorPowers ExteriorIndices ExteriorDeterminant AlternatingForms
  AlternatingZero AlternatingSum AlternatingExtension AlternatingPairing ExteriorHomogeneousProducts CovectorProducts DualityMaps ComassWedgeSymmetry
  CurrentSpaces CurrentComplementaryVectorTests CurrentDualityCoefficients CurrentBoundary
  CurrentDegreeTransport CurrentDegreeTransportComposition CurrentBoundaryDegreeTransport
  CurrentHodgeBoundaryDivergence CurrentVectorTestDivergence
  CurrentCoordinateVectorTest EuclideanCharacteristicCurrent EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext GaussGreenCurrentIdentity GaussGreenOrientationSealed
  SubmanifoldOrientationCurrentUP EuclideanSubmanifoldUP
  MeasureUP MeasureIntegralUP MeasureSubsetIntegral SummableRealFunctionUP
  HausdorffMeasure OpenSubspaceMeasure CoveringFamilyUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GaussGreenCoordinateBoundary.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variable j : nat.
Local Notation n := j.+1.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm ip).
Local Notation hNX := (inner_norm_real_norm ip).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun x (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation TE := (@current_test_space R h2 n Full hFull 0).
Local Notation theta := (@current_test_value R h2 n Full hFull 0).
Local Notation mu := (@euclidean_lebesgue_measure R n).
Local Notation H := (@hausdorff_measure R XT j).
Local Notation e := (@coordinate_basis R n).
Local Notation omega := (@euclidean_coordinate_form R n).
Local Notation top := (e_lambda e (ord_tuple n)).
Local Notation hp := (ltn0Sn j).
Local Notation hp0 := (leq_trans (leqnSn 0) hp).
Local Notation lower := (@current_vector_test_duality_lower R h2 n Full hFull 1 hp).
Local Notation lower0 := (@current_vector_test_duality_lower R h2 n Full hFull 0 hp0).
Local Notation div := (@current_vector_test_divergence R h2 n 0 Full hFull).
Local Notation cast := (@current_test_degree_transport R h2 n Full hFull
  (n-0)%N n (subn0 n)).
Local Notation castB := (@current_test_degree_transport R h2 n Full hFull
  (n-1)%N j (subn1 n)).

(** A scalar zero-vector lowered to top degree pairs with the
    Euclidean volume vector to give its scalar coefficient.
    This is the degree-zero case of Federer 1.5.2, p. 22. *)
Local Lemma lower_scalar_top_pairing c :
  pairing top (form_reindex (subn0 n)
    (@current_duality_lower_coefficient R h2 n 0 hp0 (exterior_zeroth_inclusion X c))) = c.
Proof.
change (form_include (form_reindex (subn0 n)
    (@current_duality_lower_coefficient R h2 n 0 hp0 (exterior_zeroth_inclusion X c)))
  (component_val top) = c).
rewrite form_reindex_include.
change (form_homogeneous
  (D_p (omega_lambda h2 omega (Lambda_top n)) hp0 (exterior_zeroth_inclusion X c))
    (component_val top) = c).
rewrite D_pE zeroth_inclusion_val /exterior_scalar.
rewrite (Bilinear.linZ ((@wedge_bilinear R X).2 _)) wedge_unitr linearZ.
have hTop : val (Lambda_top n) = ord_tuple n by [].
have hPair := @pairing_e_omega R h2 X n n omega e (@euclidean_coordinate_form_dual R n)
  (Lambda_top n) (Lambda_top n).
rewrite hTop eqxx in hPair.
change (form_homogeneous (omega_lambda h2 omega (Lambda_top n)) (component_val top) = 1) in hPair.
change ((c:R) * form_homogeneous (omega_lambda h2 omega (Lambda_top n)) (component_val top) = c).
by rewrite hPair mulr1.
Qed.

Variable A : set X.
Hypothesis hOpen : @open XT A.
Hypothesis hBound : @metric_set_bounded R XT A.
Hypothesis hNonempty : exists x, A x.
Local Notation B := (@closure XT A `\` A).
Hypothesis hConnected : @connected XT B.
Hypothesis hB : @is_euclidean_submanifold R n j 1 B.
Local Notation zeta := (@GaussGreenOrientation.value R h2 j A hOpen hBound
  hNonempty hConnected hB).
Local Notation volume := (@euclidean_characteristic_current R h2 n A
  (@euclidean_distribution_measure_open R n A hOpen)).
Local Notation bdry := (@current_boundary R h2 n j Full hFull volume).

(** Source for [gauss_green_coordinate_boundary_action]: the volume
    partial and surface pairing in Federer 5.2.8(1), p. 544.
    The factor (-1)^j arises from duality and divergence in
    4.1.33, p. 394. *)
Theorem gauss_green_coordinate_boundary_action (i : 'I_n) (phi : TE) (D : X -> Hom X R^o) :
  is_norm_class_one_field NX NS Full (fun x => zero_form_value (theta phi x)) D ->
  exists a : R,
  is_measure_subset_integral mu A (real_total_integrand (fun x => D x (e i))) a%:E /\
  is_measure_integral (@open_subspace_measure R XT B H)
    (real_total_integrand (fun b : set_type B => pairing (zeta b)
      (form_reindex (subn1 n) (@current_duality_lower_coefficient R h2 n 1 hp
        ((zero_form_value (theta phi (set_val b)) : R) *: exterior_first_inclusion X (e i))))))
    (((-1:R)^+j * a)%:E).
Proof.
move=>hD.
pose xi := @current_coordinate_vector_test R h2 n i phi.
pose t := cast (lower0 (div xi)).
pose a := @current_value R h2 n Full hFull n volume t.
have hVol := @euclidean_characteristic_current_action R h2 n A
  (@euclidean_distribution_measure_open R n A hOpen) t.
have hPoint : (fun x => pairing top (@current_test_value R h2 n Full hFull n t x)) =
    (fun x => D x (e i)).
  apply:funext=>x.
  rewrite /t current_test_degree_transport_values
    current_vector_test_duality_lower_values //
    (@current_coordinate_vector_test_divergence R h2 n i phi D hD x).
  exact:lower_scalar_top_pairing.
rewrite hPoint in hVol.
have hBoundary := @gauss_green_original_boundary_action R h2 j A hOpen hBound
  hNonempty hConnected hB (castB (lower xi)).
change (is_measure_integral (@open_subspace_measure R XT B H)
  (real_total_integrand (fun b : set_type B => pairing (zeta b)
    (@current_test_value R h2 n Full hFull j (castB (lower xi)) (set_val b))))
  (@current_value R h2 n Full hFull j bdry (castB (lower xi)))%:E) in hBoundary.
have hBoundaryPoint : (fun b : set_type B => pairing (zeta b)
    (@current_test_value R h2 n Full hFull j (castB (lower xi)) (set_val b))) =
    (fun b : set_type B => pairing (zeta b)
      (form_reindex (subn1 n) (@current_duality_lower_coefficient R h2 n 1 hp
        ((zero_form_value (theta phi (set_val b)) : R) *: exterior_first_inclusion X (e i))))).
  apply:funext=>b.
  by rewrite current_test_degree_transport_values current_vector_test_duality_lower_values //
    /xi current_coordinate_vector_test_value.
rewrite hBoundaryPoint in hBoundary.
pose q := (n-1)%N.
pose hq : (j=q)%N := esym (subn1 n).
pose hTop : n = q.+1 := congr1 (fun t : nat => t.+1) hq.
pose S := @current_degree_transport R h2 n Full hFull n q.+1 hTop volume.
have hAction := @current_boundary_duality_action R h2 n 0 hp Full hFull S xi.
rewrite /S -(@current_boundary_degree_transport R h2 n Full hFull j q hq volume)
  !current_degree_transport_evaluation current_test_degree_transport_composition in hAction.
have hVolumeCast : eq_trans (esym (subnSK hp)) (esym hTop) = subn0 n by apply: eq_irrelevance.
have hBoundaryCast : esym hq = subn1 n by apply: eq_irrelevance.
rewrite hVolumeCast hBoundaryCast in hAction.
have hParity : ((-1:R)^+q) = ((-1:R)^+j) by rewrite /q subn1.
rewrite hParity in hAction.
rewrite hAction in hBoundary.
exists a; split; assumption.
Qed.
End GaussGreenCoordinateBoundary.
