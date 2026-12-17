(** Federer (1969), 4.3.15, p. 455. The integral of the
    translates of the actual zero-height slice reconstructs the
    locally rectifiable cylinder, by its constant axial orientation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom TensorUP Bilinear RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormOpenDomainLaws NormFiniteLinearBound NormDifferentialLinear InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate EuclideanScalarCoordinateMaps
  EuclideanCoordinateForms EuclideanLebesgueDimensions FiniteCoordinates
  GradedComponents ExteriorGrading ExteriorHomogeneousProducts FiniteExteriorPowers ExteriorDeterminant
  AlternatingForms AlternatingCoordinates OneFormIdentification AlternatingZero AlternatingDual AlternatingPairing
  AlternatingProduct AlternatingSum CovectorProducts ScalarCoefficients ComassWedgeSymmetry
  CurrentSpaces CurrentDomain CurrentEvaluation CurrentPointEvaluation CurrentConstantFields
  CurrentScalarCutoffs CurrentScalarFormProduct CurrentSupportGeometry CurrentSupportAgreement
  CurrentContraction CurrentTestFormProduct CurrentDegreeTransport
  CurrentIntegrationCriterion CurrentTangentLocalMass IntegralCurrentClassesUP
  IntegralCurrentLocalClasses FlatCurrentsUP CurrentTranslations
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  MultivectorDualSealed SmoothTestSpaces SmoothTestEvaluation SmoothCompactSet SmoothCompactImage
  SmoothFormPullbackUP SmoothFormPullbackSealed CurrentMapDifferential
  MapSliceBallForm MapSliceDefinition MapSliceLocalFlat SlicePropertiesIntegral SliceIteratedTopTests
  SubgraphLocalHeightSliceIntegral SliceLocalFibreSupport
  PartialFunctionUP MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralAlmostEquality
  MeasureAlmostUP MeasureAlmostBasic SummableRealFunctionUP SummableRealArithmetic
  CurrentOrientedCylinder CurrentCylinderMaps CurrentCylinderAverage CurrentCylinderSliceGeometry
  CurrentCylinderSlices
  CurrentCylinderTangent CurrentCylinderVectorTest CurrentCylinderFundamentalProduct.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentCylinderSliceRepresentation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X j := (R_n R j).
Local Notation N j := (inner_norm (@euclidean_inner_productP R j)).
Local Notation hN j := (inner_norm_real_norm (@euclidean_inner_productP R j)).
Local Notation M j := (real_norm_metric_space (hN j)).
Local Notation U j := (fun _ : X j => True).
Local Notation hU j := (fun (x : X j) (_ : True) =>
  @norm_full_domain_interior R (X j) (N j) x).
Local Notation C j := (@current_space R h2 n (U n) (hU n) j).
Local Notation DT j d := (@current_test_space R h2 j (U j) (hU j) d).
Local Notation ST j d := (@current_smooth_space R h2 j (U j) (hU j) d).
Local Notation hE j d := (@current_smooth_space_laws R h2 j (U j) (hU j) d).
Local Notation tv j d := (@current_test_value R h2 j (U j) (hU j) d).
Local Notation ev j d := (@current_smooth_value R h2 j (U j) (hU j) d).
Local Notation inc j d := (smooth_test_inclusion (hE j d)).
Local Notation cv d := (@current_value R h2 n (U n) (hU n) d).
Local Notation tspt j := (@current_test_support R h2 n j (U n) (hU n)).
Local Notation spt j := (@current_support R h2 n (U n) (hU n) j).
Local Notation LRect j := (@is_locally_rectifiable_current R h2 n (U n) (hU n) j).
Local Notation LFlat j := (@is_locally_flat_current R h2 n j (U n) (hU n)).
Local Notation Rep j := (@is_integration_representable_current R h2 n j (U n) (hU n)).
Local Notation UT := (current_domain R n (U n)).
Local Notation E := (@euclidean_one_embed R).
Local Notation tcoord := (@euclidean_one_project R).
Local Notation L := (@euclidean_lebesgue_measure R 1).
Local Notation hL := (@euclidean_lebesgue_is_measure R 1).
Local Notation Omega := (@map_slice_volume_form R h2 1).
Local Notation Coeff := (@slice_iterated_top_form_coefficient R 1).
Local Notation d := (1+k)%N.
Local Notation m := (k+1)%N.
Local Notation Tr := (@current_degree_transport R h2 n (U n) (hU n) m d (addnC k 1)).
Local Notation TrT := (@current_test_degree_transport R h2 n (U n) (hU n) d m (addnC 1 k)).
Variable u : X n.
Hypothesis hu : N n u = 1.
Local Notation f := (@current_cylinder_height R n u).
Local Notation F := (@current_cylinder_height_map R n u).
Local Notation hF := (@current_cylinder_height_locally_lipschitz R n u hu).
Local Notation FS := (@current_cylinder_height_smooth R n u).
Local Notation image := (fun (x : X n) (_ : U n x) => Logic.I).
Local Notation Pb := (@SmoothFormPullback.operator R h2 n 1 1 (U n) (U 1)
  (hU n) (hU 1) F image FS).
Local Notation alpha := (@current_cylinder_covector R n u).
Local Notation Field := (@current_constant_form R h2 n (U n) (hU n) 1 alpha).
Local Notation TestW a := (@current_test_form_product R h2 n 1 k (U n) (hU n) a).
Local Notation Iv := (@current_cylinder_vector_test R h2 n k u).
Local Notation V := (@current_cylinder_vector_product R h2 n k u).
Local Notation tau j t := (@current_translation_pushforward R h2 n j (t*:u)).
Local Notation Avg S hS := (@current_cylinder_average R h2 n d u hu S hS).
Local Notation Prod S hS := (@current_cylinder_fundamental_product R h2 n k u hu S hS).
Local Notation LSlice T hT y := (@map_slice_local R h2 n 1 k (U n) (hU n) F hF T hT y).
Local Notation At T hT y S := (@is_map_slice_local_at R h2 n 1 k (U n) (hU n)
  F hF T hT y S).

(** The volume covector in the one-dimensional instance of
    Federer 4.3.15, p. 455, is the coordinate form of
    4.1.6, pp. 351–352. *)
Local Lemma cylinder_volume_one :
  Coeff Omega = 1 /\ Omega = @euclidean_coordinate_form R 1 ord0.
Proof.
have hPair := @euclidean_coordinate_products_dual R h2 1 1 (Lambda_top 1) (Lambda_top 1).
rewrite eqxx in hPair.
split; first exact hPair.
have hT : ord_tuple 1 = [tuple (ord0 : 'I_1)].
  by apply: eq_from_tnth => i; rewrite (ord1 i) tnth_ord_tuple.
have hCoeff : Coeff (@euclidean_coordinate_form R 1 ord0) = 1.
  rewrite /slice_iterated_top_form_coefficient hT pairing_e_lambda.
  change ((@euclidean_coordinate_form R 1 ord0) [tuple @coordinate_basis R 1 ord0] = 1).
  by rewrite euclidean_coordinate_form_dual eqxx.
have h := @slice_iterated_top_form_expansion R h2 1 (@euclidean_coordinate_form R 1 ord0).
by rewrite hCoeff scale1r in h.
Qed.

(** The pullback of the oriented time covector is df, the
    height differential of Federer 4.3.15, p. 455, by the
    linear differential of 3.1.1(3), p. 210, and 4.1.6, p. 354. *)
Local Lemma cylinder_volume_pullback (omega : DT 1 1) x :
  tv 1 1 omega (F x) = Omega -> ev n 1 (Pb (inc 1 1 omega)) x = alpha.
Proof.
move=> hx.
have hB := @norm_finite_linear_bounded R (X n) (X 1) (N n) (N 1) (hN n) (hN 1)
  n (@coordinate_basis R n) (@coordinate_basisP R n) F.
have hD := @norm_differential_linear R (X n) (X 1) (N n) (N 1) (hN n) (hN 1)
  (U n) x F (hU n x Logic.I) hB.
rewrite (@smooth_form_pullback_values R n 1 1 (U n) (U 1) (ST 1 1) (ST n 1)
  (ev 1 1) (ev n 1) F Pb
  (@SmoothFormPullback.laws R h2 n 1 1 (U n) (U 1) (hU n) (hU 1) F image FS)
  (inc 1 1 omega) x F Logic.I hD).
change (A_m_dual (hom_as_linear F) (tv 1 1 omega (F x)) = alpha).
rewrite hx cylinder_volume_one.2.
apply: one_hom_injective; apply: hom_ext=> y.
rewrite !one_homE A_m_dualE.
have -> : map_tuple (hom_as_linear F) [tuple y] = [tuple F y] by apply: val_inj.
rewrite /euclidean_coordinate_form /current_cylinder_covector !one_formE.
change ((@euclidean_one_embed R (f y)) ord0 = f y).
by rewrite /euclidean_one_embed ffunE.
Qed.

(** Federer 4.3.2(1), p. 438, applied to the smooth
    compact time-volume test of 4.3.1, p. 435. The weighted
    fibre pairing equals the unweighted pairing when the
    weight is one on the image of the compact test support. *)
Local Lemma cylinder_slice_integral (T : C m) (hT : LFlat m T) (S : C k) :
  (forall t, At T hT (E t) (tau k t S)) ->
  forall chi : DT n k,
  is_measure_integral L (real_total_integrand (fun y => cv k (tau k (tcoord y) S) chi))
    (cv m T (TrT (TestW Field chi)))%:E.
Proof.
move=> hSlice chi.
have [K hK] := smooth_test_support_bound (hE n k) chi.
pose J := @smooth_compact_image R (X n) (X 1) (N n) (N 1) (hN n) (hN 1)
  (U n) (U 1) F image (norm_class_continuous (FS 0%N)) K.
have [gamma [A [_ [hJA [_ hOne]]]]] :=
  @current_compact_scalar_cutoff R h2 1 (U 1) (hU 1) J.
pose omega := @current_test_degree_transport R h2 1 (U 1) (hU 1) (1+0)%N 1
  (addn0 1) (@current_test_form_product R h2 1 1 0 (U 1) (hU 1)
    (@current_constant_form R h2 1 (U 1) (hU 1) 1 Omega) gamma).
have hOmega y : smooth_compact_carrier J y -> tv 1 1 omega y = Omega.
  move=> hy; rewrite /omega current_test_degree_transport_values.
  rewrite (@current_test_form_product_values R h2 1 1 0 (U 1) (hU 1)
    (@current_constant_form R h2 1 (U 1) (hU 1) 1 Omega) gamma y Logic.I).
  by rewrite current_constant_form_values // (hOne y (hJA y hy))
    current_form_wedge_zero_scalar scale1r.
pose Phi y := Coeff (tv 1 1 omega y).
have [hPhi hVol] := @slice_iterated_top_test_scalar R h2 1 omega.
have hI := @subgraph_local_slice_smooth_test_integral R h2 n 1 k (U n) (hU n)
  F hF FS T hT chi Phi omega hPhi hVol.
rewrite current_contraction_evaluation current_degree_transport_evaluation in hI.
have hd : esym (addnC k 1) = addnC 1 k := Prop_irrelevance _ _.
have hEqD : TrT (TestW (Pb (inc 1 1 omega)) chi) = TrT (TestW Field chi).
  congr (TrT _).
  apply: (smooth_test_values_extensional (hE n d))=> x _.
  change (tv n d (TestW (Pb (inc 1 1 omega)) chi) x = tv n d (TestW Field chi) x).
  rewrite !(@current_test_form_product_values R h2 n 1 k (U n) (hU n) _ chi x Logic.I).
  case: (pselect (smooth_compact_carrier K x))=> hx.
  - have hFx : smooth_compact_carrier J (F x) by exists x.
    by rewrite (cylinder_volume_pullback (hOmega _ hFx)) current_constant_form_values.
  have hZero := @map_slice_test_value_outside R h2 n (U n) (hU n) k
    chi x Logic.I (fun hx' => hx (hK x hx')).
  by rewrite hZero !(bil0r (@form_wedge_bilinear R h2 (X n) R^o _
    (scalar_bilinear R) 1 k)).
rewrite hd hEqD in hI.
have hChange y : Phi y * cv k (LSlice T hT y) chi = cv k (tau k (tcoord y) S) chi.
  have hZ : At T hT y (tau k (tcoord y) S).
    by have h := hSlice (tcoord y); rewrite euclidean_one_projectK in h.
  have hE : tau k (tcoord y) S = LSlice T hT y.
    exact: (map_slice_local_at_unique hZ (xgetPex 0 (ex_intro _ _ hZ))).
  rewrite -hE.
  case: (pselect (smooth_compact_carrier J y))=> hy.
  - by rewrite /Phi (hOmega y hy) cylinder_volume_one.1 mul1r.
  have hZero : cv k (tau k (tcoord y) S) chi = 0.
    apply: current_test_disjoint_support_zero=> x hx hChi.
    have [hFx _] := @slice_local_fibre_support R h2 n 1 k F hF T hT y
      (tau k (tcoord y) S) hZ x hx.
    apply: hy; exists x; first exact: hK x hChi.
    exact hFx.
  by rewrite hZero mulr0.
by rewrite (funext hChange) in hI.
Qed.

(** The axial test is reconstructed by 1.5.3, p. 23,
    almost everywhere for the orientation of Federer 4.1.7,
    pp. 357–358. This is the last pairing of the cylinder
    formula in 4.3.15, p. 455. *)
Local Lemma cylinder_rebuild_action (T : C m) (hT : Rep m T)
    (phi : DT n d) :
  @current_cylinder_tangent R h2 n m u T hT ->
  cv d (Tr T) phi = (-1)^+k * cv m T (TrT (TestW Field (Iv phi))).
Proof.
move=> hTan.
rewrite current_degree_transport_evaluation
  (Prop_irrelevance (esym (addnC k 1)) (addnC 1 k)).
pose mu := @NormalisedCurrent.measure R h2 n m (U n) (hU n) T hT.
pose xi := @NormalisedCurrent.auxiliary_density R h2 n m (U n) (hU n) T hT.
pose c := (-1 : R)^+k.
pose chi := TrT (TestW Field (Iv phi)).
have hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m (U n) (hU n) T hT).
have hm := distribution_representation_measure hBase.
have hValue (psi : DT n m) : is_measure_integral mu (real_total_integrand
    (fun z : UT => pairing (xi z) (tv n m psi (set_val z)))) (cv m T psi)%:E.
  have h := distribution_representation_action hBase psi.
  change (is_measure_integral mu (real_total_integrand (fun z : UT =>
    @MultivectorDual.evaluation R (X n) m (xi z) (tv n m psi (set_val z))))
    (cv m T psi)%:E) in h.
  have e z := @MultivectorDual.laws R (X n) m (xi z) (tv n m psi (set_val z)).
  by rewrite (funext e) in h.
have hc := @real_total_integral_scale R UT mu hm
  (fun z => pairing (xi z) (tv n m chi (set_val z))) (cv m T chi) c (hValue chi).
have hAs := @current_cylinder_auxiliary_tangent R h2 n m u T hT hTan.
have hEq : measure_almost_equal mu
    (real_total_integrand (fun z : UT => pairing (xi z) (tv n m (TrT phi) (set_val z))))
    (real_total_integrand (fun z : UT => c*pairing (xi z) (tv n m chi (set_val z)))).
  apply: (measure_almost_everywhere_mono hm _ hAs)=> z hz.
  exists (pairing (xi z) (tv n m (TrT phi) (set_val z)))%:E; split.
  - by apply/real_total_integrand_graph.
  apply/real_total_integrand_graph; congr (_%:E).
  rewrite /chi !current_test_degree_transport_values.
  rewrite (@current_test_form_product_values R h2 n 1 k (U n) (hU n)
    Field (Iv phi) (set_val z) (set_valP z)).
  rewrite (@current_constant_form_values R h2 n (U n) (hU n) 1 alpha
    (set_val z) (set_valP z)) current_cylinder_vector_test_value.
  have hPair a : pairing (xi z) a = form_include a (component_val (xi z))
    by rewrite /form_include homogeneous_includeE pairing_form_homogeneous.
  rewrite {1}hPair form_reindex_include.
  exact: esym (@current_cylinder_axial_test_pairing R h2 n k u (xi z)
    (tv n d phi (set_val z)) hu hz).
exact: EFin_inj (measure_integral_unique
  (measure_integral_almost_equal hm (hValue (TrT phi)) hEq) hc).
Qed.

(** Source for [federer_4_3_15_rectifiable_representation]:
    both original products of Federer 4.3.15, p. 455, for
    the actual section at height zero. The current degree
    transports identify k+1 with 1+k. *)
Theorem federer_4_3_15_rectifiable_representation (T : C m)
    (hRect : LRect m T) (hC : @is_oriented_current_cylinder R h2 n m u T) :
  let hT := locally_integral_flat_current_is_locally_flat
    (locally_rectifiable_current_is_integral_flat hRect) in
  let S := LSlice T hT (E 0) in
  exists hS : spt k S `<=` [set x : X n | f x = 0],
    Tr T = Prod S hS /\ Tr T = (-1)^+k *:
      Avg (V S) (@current_cylinder_wedge_bounded R h2 n k u S hS).
Proof.
move=> hT S.
have [_ [_ [hS hAll]]] := @federer_4_3_15_axial_slices R h2 n k u hu T hT hRect hC.
exists hS.
have hAvgEq : Tr T = (-1)^+k *:
    Avg (V S) (@current_cylinder_wedge_bounded R h2 n k u S hS).
  apply: (@current_values_extensional R h2 n d (U n) (hU n))=> phi.
  have hRep := @current_tangent_locally_rectifiable_representable R h2 n m (hU n) T hRect.
  have hm : (0<m)%N by rewrite addn1.
  have hTan := @current_cylinder_rectifiable_tangent R h2 n m u T hRep hm hRect hC.
  have hI := @cylinder_slice_integral T hT S hAll (Iv phi).
  have hA := @current_cylinder_average_action R h2 n d u hu (V S)
    (@current_cylinder_wedge_bounded R h2 n k u S hS) phi.
  have hAct y := @current_cylinder_vector_translated_action R h2 n k u S (tcoord y) phi.
  rewrite (funext hAct) in hA.
  rewrite current_value_scale (cylinder_rebuild_action phi hTan).
  by rewrite (EFin_inj (measure_integral_unique hI hA)).
split; last exact hAvgEq.
rewrite (@current_cylinder_fundamental_product_equation R h2 n k u hu S hS).
exact hAvgEq.
Qed.
End CurrentCylinderSliceRepresentation.
