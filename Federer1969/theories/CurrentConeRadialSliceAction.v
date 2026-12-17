(** Federer (1969), 4.3.14, p. 453. Radial contraction followed by
    the right interior recovers the cone's action on a punctured test. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom HomogeneousHom BoundedHom TensorUP Bilinear GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm InnerNormalization
  HilbertFormCompactness GradedComponents ExteriorPowers ExteriorGrading ExteriorHomogeneousProducts ModuleQuotient AssociatedSubspace
  AlternatingForms AlternatingExtension AlternatingSum HomogeneousSum AlternatingPairing AlternatingProduct ScalarCoefficients PairingLinear
  ComassWedgeSymmetry InteriorOneDegree OneCovectorInterior
  CurrentSpaces CurrentDomain CurrentDegreeTransport CurrentIntegrationCriterion
  CurrentTangentLocallyRectifiableDensity NormalisedCurrentSealed MultivectorDualSealed
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  CurrentPositiveInteriorPairing CurrentSupportGeometry
  MapSliceLocalFlat MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralAlmostEquality MeasureIntegralUniqueness SummableRealArithmetic SummableRealFunctionUP
  CurrentConeRadialCovector CurrentConeRadialOrientation CurrentConeRadialPairings.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeRadialSliceAction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation U := (@setT X).
Local Notation hU := (fun (x : X) (_ : True) => norm_full_domain_interior N x).
Local Notation UT := (current_domain R n U).
Local Notation C j := (@current_space R h2 n U hU j).
Local Notation DT j := (@current_test_space R h2 n U hU j).
Local Notation cv j := (@current_value R h2 n U hU j).
Local Notation tv j := (@current_test_value R h2 n U hU j).
Local Notation tspt j := (@current_test_support R h2 n j U hU).
Local Notation Rad := (@current_cone_radial_covector R n).
Local Notation m := (k+1)%N.
Local Notation d := (1+k)%N.
Local Notation e := (etrans (addnC 1 k) (addn1 k)).
Local Notation Rep := (@is_integration_representable_current R h2 n m U hU).
Local Notation Tr := (@current_test_degree_transport R h2 n U hU d m (addnC 1 k)).

(** Federer (1969), 4.3.14, p. 453. With [e=x/|x|], the
    decomposition of 1.5.3, p. 23, writes
    [xi=e ∧ (xi⌞Df)]. The pairing rule of 1.5.1, pp. 21–22,
    gives the stated sign when [e] is moved to the right in [phi]. *)
Lemma current_cone_radial_contraction_action (T : C m) (hT : Rep T)
    (phi : DT d) (psi : DT k) (chi : DT m) :
  current_has_radial_orientation hT ->
  ~ tspt d phi 0 -> ~ tspt k psi 0 ->
  (forall z, tv k psi z = v_interior (inner_normalize ip z) (form_reindex e (tv d phi z))) ->
  (forall z, tv m chi z = form_reindex (addnC 1 k)
      (form_wedge h2 (scalar_bilinear R) (Rad z) (tv k psi z))) ->
  cv m T (Tr phi) = (-1)^+k * cv m T chi.
Proof.
move=> hRad hOff hOffPsi hPsi hChi.
pose mu := @NormalisedCurrent.measure R h2 n m U hU T hT.
pose xi := @NormalisedCurrent.auxiliary_density R h2 n m U hU T hT.
pose c := (-1:R)^+k.
have hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m U hU T hT).
have hm := distribution_representation_measure hBase.
have hValue (a : DT m) : is_measure_integral mu (real_total_integrand
    (fun z : UT => pairing (xi z) (tv m a (set_val z)))) (cv m T a)%:E.
  have h := distribution_representation_action hBase a.
  change (is_measure_integral mu (real_total_integrand (fun z : UT =>
    @MultivectorDual.evaluation R X m (xi z) (tv m a (set_val z))))
    (cv m T a)%:E) in h.
  have hD z := @MultivectorDual.laws R X m (xi z) (tv m a (set_val z)).
  by rewrite (funext hD) in h.
have hs := @real_total_integral_scale R UT mu hm _ (cv m T chi) c (hValue chi).
have hPair j (w : exterior_power X j) (b : A_m X R^o j) :
    pairing w b = form_include b (component_val w).
  by rewrite /form_include homogeneous_includeE pairing_form_homogeneous.
have hAs := @current_cone_auxiliary_radial_orientation R h2 n m T hT hRad.
have hEq : measure_almost_equal mu
    (real_total_integrand (fun z : UT => pairing (xi z) (tv m (Tr phi) (set_val z))))
    (real_total_integrand (fun z : UT => c * pairing (xi z) (tv m chi (set_val z)))).
  apply: (measure_almost_everywhere_mono hm _ hAs)=> z hz.
  exists (pairing (xi z) (tv m (Tr phi) (set_val z)))%:E; split.
  - exact/real_total_integrand_graph.
  apply/real_total_integrand_graph; congr (_%:E).
  pose x := set_val z.
  have hPhi := @current_test_degree_transport_values R h2 n U hU d m (addnC 1 k) phi x.
  rewrite hPhi hChi.
  case: (altP (x =P 0))=> hx.
  - rewrite -/x hx.
    have a0 := @map_slice_test_value_outside R h2 n U hU d phi 0 Logic.I hOff.
    have b0 := @map_slice_test_value_outside R h2 n U hU k psi 0 Logic.I hOffPsi.
    by rewrite a0 b0 (bil0r (@form_wedge_bilinear R h2 X R^o _ (scalar_bilinear R) 1 k))
      !linear0 -!pairing_rightE !linear0 mulr0.
  pose w := exterior_reindex (addn1 k) (xi z).
  have hW : FedererSimple.T w x.
    apply/(@FedererSimple.TE R X k.+1 w x).
    rewrite exterior_reindexE.
    exact: (@FedererSimple.TE R X m (xi z) x).1 hz.
  have hPhiPair : pairing (xi z) (form_reindex (addnC 1 k) (tv d phi x)) =
      pairing w (form_reindex e (tv d phi x)).
    by rewrite !hPair !form_reindex_include /w exterior_reindexE.
  rewrite hPhiPair (@current_cone_radial_vector_split R h2 n k x w hx hW)
    current_cone_radial_right_interior -hPsi current_positive_interior_pairing.
  by rewrite hPair form_reindex_include /w exterior_reindexE.
exact: EFin_inj (measure_integral_unique
  (measure_integral_almost_equal hm (hValue (Tr phi)) hEq) hs).
Qed.
End CurrentConeRadialSliceAction.
