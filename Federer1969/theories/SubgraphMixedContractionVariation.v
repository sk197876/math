(** Federer (1969), 4.5.9, p. 487. The mixed-coordinate scalar
    contraction has variation bounded by the graph pushforward of
    the corresponding lower-coordinate contraction of the base boundary. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormMetricScaleContinuity
  InnerNorm GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  ExteriorGrading ExteriorMaps AlternatingForms AlternatingPairing
  PairingLinear Bilinear
  AlternatingZero OneCovectorInterior LipschitzUP RealMetricBackground
  CurrentDomain CurrentDomainGeometry CurrentSpaces CurrentBoundary
  CurrentCoefficientNorms CurrentDiracDensity CurrentScalarUnitNorm
  CurrentMultivectorDual MultivectorDualSealed
  WeakEvaluationMeasurableCoordinates OpenFamilyTopologyMathcomp
  CurrentDensityNormMeasurable OpenCurrentDensityUP CurrentNormDensityRadon
  CurrentConstantFields CurrentDegreeTransport CurrentTestFormProduct
  CurrentScalarFormProduct CurrentZeroCovectorMaps CurrentContraction
  CurrentRepresentedDensityVariation CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentWeakSequenceLimit CurrentWeakCompactTestBounds CurrentDualNorm
  DistributionIntegrationRepresentationUP NormalisedCurrentSealed
  EuclideanLebesgueDimensions EuclideanFullDomainMeasure
  ProperMapUP ProperMapComposition RadonProperPushforward
  SubtypeCompactHausdorff IsotropyGroupTopology
  MeasureUP MeasureBasic MeasurePushforward MeasureDensity
  MeasureIntegralUP MeasureIntegralComparison MeasureSubsetGraphComparison
  DensityCharacteristicIntegral RealTotalCharacteristicBounds
  MeasurableFunctionUP MeasurableTotalBasic BorelFunctionBasic
  PartialFunctionBasic SummableRealFunctionUP MeasureAlmostBasic
  RealFunctionalNormUP RadonMeasureUP RadonBorelRegularity
  RadonCompactScalarIntegral RadonWeightedPushforwardIntegral
  CompactSupportFunctionUP FunctionLatticeUP
  NormalTopSlab NormalTopSlabForm NormalTopForms NormalTopCoefficient
  SubgraphCurrentBoundary SubgraphGraphMap SubgraphGraphOrientation
  SubgraphGraphRadon SubgraphMixedContractionAction SubgraphCurrentStatement
  SubgraphBaseBoundaryVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphMixedContractionVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation EX := (real_norm_metric_space hNX).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation VT := (current_domain R n setT).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation CB j := (@current_space R h2 n setT hV j).
Local Notation dB j := (@current_test_space R h2 n setT hV j).
Local Notation tvB j := (@current_test_value R h2 n setT hV j).
Local Notation cvB j := (@current_value R h2 n setT hV j).
Local Notation DX j := (@current_test_space R h2 (n + 1) setT hU j).
Local Notation tvX j := (@current_test_value R h2 (n + 1) setT hU j).
Local Notation cvX j := (@current_value R h2 (n + 1) setT hU j).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation p := (@normal_top_projection R n).
Local Notation last := (@normal_top_last_covector R n).
Local Notation mu := (@euclidean_full_domain_measure R n).
Local Notation hm := (euclidean_full_domain_measure_laws R n).1.
Local Notation hr := (euclidean_full_domain_measure_laws R n).2.
Local Notation VN j := (@current_vector_mass R h2 n j).
Local Notation hVN j := (@current_vector_mass_real_norm R h2 n j).
Local Notation one := (@current_scalar_multivector_unit R n).
Local Notation ed j := (@MultivectorDual.evaluation R Z j).
Local Notation repB := (@is_integration_representable_current R h2 n 0 setT hV).
Local Notation repX :=
  (@is_integration_representable_current R h2 (n + 1) 0 setT hU).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation S := (@subgraph_current_boundary R h2 n f).
Local Notation g := (subgraph_graph_map f).
Local Notation lift := (fun x : EZ => @euclidean_full_domain_point R (n + 1)
  (g x)).
Local Notation lifted := (fun x : VT => lift (set_val x)).
Local Notation delta x := (exterior_power_map (hom_as_linear p) d
  (positive_one_covector_interior h2 (subgraph_graph_orientation f x) last)).
Local Notation xiB := (fun x : VT => - delta (set_val x)).

Variable T : CB n.
Variable eta : A_m Z R^o d.
Local Notation Bwide := (@current_degree_transport R h2 n setT hV
  d (d + 0) (esym (addn0 d)) (bd T)).
Local Notation bform := (@current_constant_form R h2 n setT hV d eta).
Local Notation Bcur := (@current_contraction R h2 n d 0 setT hV bform Bwide).
Local Notation xbcur := (@subgraph_mixed_covector R h2 d eta).
Local Notation xform := (@current_constant_form R h2 (n + 1) setT hU n xbcur).
Local Notation Xwide := (@current_degree_transport R h2 (n + 1) setT hU
  n (n + 0) (esym (addn0 n)) S).
Local Notation Q := (@current_contraction R h2 (n + 1) n 0 setT hU xform Xwide).
Local Notation s := (fun x : VT => pairing (xiB x) eta).
Local Notation xi := (fun x : VT => s x *: one).
Local Notation w := (fun x : VT => VN 0 (xi x)).
Local Notation wI := (real_total_integrand w).
Local Notation lambda := (measure_with_density mu wI).
Local Notation nu := (measure_pushforward lifted lambda).

Section WithBoundaryRepresentation.
Hypothesis hBoundary : @is_current_integration_representation R h2 n d
  setT hV (bd T) mu xiB.

(** Source for [subgraph_mixed_source_mass]: the mass of the scalar
    density in the mixed comparison of Federer 4.5.9, p. 487, is
    the absolute pairing of the base boundary density with the
    omitted coordinate form, by 4.1.7, p. 358. *)
Local Lemma subgraph_mixed_source_mass x : w x = `|s x|.
Proof.
change (VN 0 (s x *: one) = `|s x|).
by rewrite (real_seminorm_scale (hVN 0).1)
  current_scalar_multivector_unit_mass mulr1.
Qed.

(** Source for [subgraph_mixed_source_weak_measurable]: in the mixed
    comparison of Federer 4.5.9, p. 487, the scalar density is
    measurable by weak measurability of the base boundary density. *)
Local Lemma subgraph_mixed_source_weak_measurable :
  is_measure_measurable_function mu (partial_function_total
    (fun x => (xi x : open_family_topological_space
      (@current_multivector_weak_laws R n 0).1))).
Proof.
have hs := @weak_evaluation_measurable_coordinates R VT (A_m Z R^o d)
  (exterior_power Z d) (fun v a => ed d v a)
  (@current_multivector_weak_opens R n d)
  (@current_multivector_weak_laws R n d) mu hm xiB
  (distribution_representation_weak_measurable hBoundary) eta.
have e : (fun x : VT => ed d (xiB x) eta) = s.
  by apply: funext => x; rewrite MultivectorDual.laws.
rewrite e in hs.
pose orbit := fun a : real_line_metric R =>
  (a *: one : real_norm_metric_space (hVN 0)).
have hOrbit : continuous orbit :=
  @real_norm_metric_scalar_orbit_continuous R (exterior_power Z 0)
    (VN 0) (hVN 0) one.
have hXi := @measurable_total_borel_postcomposition R VT
  (real_line_metric R) (real_norm_metric_space (hVN 0)) mu hm s orbit hs
  (continuous_borel_function hOrbit).
exact: (@current_density_weak_topology_measurable R h2 n 0 VT mu hm xi hXi).
Qed.

(** Source for [subgraph_mixed_source_density_integrable]: the
    scalar pairing in Federer 4.5.9, p. 487, preserves finite integrals
    on compact sets by the mass/comass bound of 4.1.7, p. 358. *)
Local Lemma subgraph_mixed_source_density_integrable :
  @is_locally_integrable_open_current_density R h2 n 0 setT mu xi.
Proof.
split; first exact: subgraph_mixed_source_weak_measurable.
move=> K hK.
have hW := @current_density_mass_measurable R h2 n 0 VT mu hm xi
  subgraph_mixed_source_weak_measurable.
have hPos x : 0 <= w x := real_seminorm_nonnegative (hVN 0).1 _.
have hWPos := real_total_nonnegative_almost hm hPos.
have hLambda := measure_with_density_is_measure hm hWPos.
have hI := measurable_density_subset_integral hm
  (measure_with_density_laws mu wI) hWPos hW
  (radon_compact_measurable hm hr hK).
have [b hB] := distribution_representation_compact_norm hBoundary hK.
pose c := @current_form_comass R h2 n d eta + 1.
have hC0 := real_seminorm_nonnegative
  (@current_form_comass_real_norm R h2 n d).1 eta.
have hc : 0 < c := ltr_wpDl hC0 ltr01.
have hLe := @measure_subset_graph_integral_comparison R VT mu K wI
  (real_total_integrand (fun x => VN d (xiB x))) c _ _ hm hc hI hB.
have hBound : (lambda K <= c%:E * b%:E)%E.
  apply: hLe.
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_true hm)) => x _ _.
  exists (w x)%:E, (VN d (xiB x))%:E; split.
    exact/real_total_integrand_graph.
  split; first exact/real_total_integrand_graph.
  rewrite -EFinM lee_fin subgraph_mixed_source_mass.
  have hPair := real_functional_norm_bound
    (@current_mass_pairing_norm R h2 n d (xiB x)) eta.
  apply: le_trans hPair _.
  change (VN d (xiB x) * @current_form_comass R h2 n d eta <=
    c * VN d (xiB x)).
  by rewrite /c mulrDl mul1r [@current_form_comass R h2 n d eta * _]mulrC
    lerDl (real_seminorm_nonnegative (hVN d).1).
have hNum : lambda K \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative hLambda K)).
  apply: le_lt_trans hBound _; by rewrite -EFinM ltry.
exists (fine (lambda K)); by rewrite fineK.
Qed.

(** Source for [subgraph_mixed_source_representation]: the boundary
    paired with the surviving lower coordinate covectors in Federer
    4.5.9, p. 487, has the paired scalar as its actual density,
    by the original contraction action of 4.1.7, pp. 355–356. *)
Local Lemma subgraph_mixed_source_representation :
  @is_current_integration_representation R h2 n 0 setT hV Bcur mu xi.
Proof.
have hField := subgraph_mixed_source_density_integrable.
constructor; [exact: hm | exact: hr | exact: hField.1 | exact: hField.2 |].
move=> psi.
rewrite current_contraction_evaluation current_degree_reverse_evaluation.
pose phi := @current_test_degree_transport R h2 n setT hV
  (d + 0) d (addn0 d)
  (@current_test_form_product R h2 n d 0 setT hV bform psi).
fold phi.
have hAct := distribution_representation_action hBoundary phi.
change (is_measure_integral mu
  (real_total_integrand (fun x : VT => ed d (xiB x) (tvB d phi (set_val x))))
  (cvB d (bd T) phi)%:E) in hAct.
have e : (fun x : VT => ed d (xiB x) (tvB d phi (set_val x))) =
    (fun x : VT => ed 0 (xi x) (tvB 0 psi (set_val x))).
  apply: funext => x; rewrite !MultivectorDual.laws.
  rewrite /phi current_test_degree_transport_values
    (@current_test_form_product_values R h2 n d 0 setT hV bform psi
      (set_val x) Logic.I)
    (@current_constant_form_values R h2 n setT hV d eta (set_val x) Logic.I).
  rewrite -{1}(zero_form_valueK (tvB 0 psi (set_val x)))
    current_form_wedge_zero_scalar.
  rewrite (linZ ((@pairing_bilinear R Z R^o d).2 _))
    (linZ ((@pairing_bilinear R Z R^o 0).1 _))
    current_scalar_multivector_unit_pairing.
  change (zero_form_value (tvB 0 psi (set_val x)) * s x =
    s x * zero_form_value (tvB 0 psi (set_val x))).
  exact: mulrC.
by rewrite e in hAct.
Qed.

(** Source for [subgraph_mixed_variation_le_graph_of_representation]:
    the mixed-coordinate variation comparison in Federer 4.5.9,
    p. 487, under the explicit Lebesgue-density representation of
    the base boundary. The sign of the test action disappears in
    the absolute scalar bound defining the variation. *)
Lemma subgraph_mixed_variation_le_graph_of_representation :
  exists hB : repB Bcur, exists hQ : repX Q, forall A,
    (@CurrentOpenAmbientVariation.value R h2 (n + 1) 0 setT hU Q hQ A <=
    measure_pushforward g
      (@CurrentOpenAmbientVariation.value R h2 n 0 setT hV Bcur hB) A)%E.
Proof.
have hField := subgraph_mixed_source_density_integrable.
have hRep := subgraph_mixed_source_representation.
have hB : repB Bcur by exists mu, xi.
exists hB.
have hW := @current_density_mass_measurable R h2 n 0 VT mu hm xi hField.1.
have hPos x : 0 <= w x := real_seminorm_nonnegative (hVN 0).1 _.
have hWPos := real_total_nonnegative_almost hm hPos.
have hLambda := measure_with_density_is_measure hm hWPos.
have hLambdaR := @current_mass_density_radon R h2 n 0 setT hV
  mu hm hr xi hField.
have [hLift hProper] := subgraph_graph_lift_proper hLip.
have hLifted : continuous lifted.
  move=> x; exact: (continuous_comp (@set_type_val_continuous EZ setT x)
    (hLift (set_val x))).
have hProperLifted : is_proper_map lifted.
  exact: (@proper_map_composition VT EZ UT set_val lift
    (@set_type_val_proper EZ setT (@closedT EZ)) hProper).
have hNu := measure_pushforward_is_measure lifted hLambda.
have hNuR := @proper_continuous_radon_pushforward R VT UT lambda
  hLambda hLambdaR lifted (@set_type_hausdorff EX setT (@metric_hausdorff R EX))
  (@current_domain_locally_compact R (n + 1) setT hU) hLifted hProperLifted.
have hWeak : @is_current_weak_sequence_limit R h2 (n + 1) 0 setT hU
    (fun _ => Q) Q.
  by move=> psi e he; exists 0%N => i _; rewrite subrr normr0.
have hBounds h (hH : positive_function_lattice
    (@compactly_supported_continuous_functions R UT) h) :
    exists b : nat -> R,
      (forall eps : R, 0 < eps -> exists N : nat, forall i : nat,
        (N <= i)%N -> `|b i - radon_positive_compact_integral hNu hNuR h| <
          eps) /\
      forall i (psi : DX 0),
        (forall y : UT, @current_form_comass R h2 (n + 1) 0
          (tvX 0 psi (set_val y)) <= h y) -> cvX 0 Q psi <= b i.
  exists (fun _ => radon_positive_compact_integral hNu hNuR h).
  split; first by move=> e he; exists 0%N => i _; rewrite subrr normr0.
  move=> _ psi hPsi.
  have hAct := @subgraph_mixed_graph_contraction_action R h2 d f hLip eta psi.
  have hI := euclidean_full_domain_real_integral hAct.
  have hH' := @radon_weighted_pushforward_compact_integral R VT UT mu
    lambda hm hr hLambda hLambdaR w lifted (measure_with_density_laws mu wI)
    hW hWPos hLifted hNu hNuR h hH.
  have hLe := @measure_integral_monotone R VT mu hm _ _ _ _ hI hH'.
  rewrite -lee_fin; apply: hLe.
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_true hm)) => x _.
  pose a := zero_form_value (tvX 0 psi (g (set_val x))).
  exists (a * ((-1 : R)^+d * pairing (delta (set_val x)) eta))%:E,
    (h (lifted x) * w x)%:E; split; first exact/real_total_integrand_graph.
  split; first exact/real_total_integrand_graph.
  rewrite lee_fin; apply: le_trans (ler_norm _) _.
  rewrite !normrM normrX normrN normr1 expr1n mul1r.
  have ePair : s x = - pairing (delta (set_val x)) eta.
    by rewrite -!pairing_leftE linearN.
  rewrite subgraph_mixed_source_mass ePair normrN.
  change (`|a| * `|pairing (delta (set_val x)) eta| <=
    h (lifted x) * `|pairing (delta (set_val x)) eta|).
  have hPsiAt := hPsi (lifted x).
  rewrite current_zero_form_coefficient_norm in hPsiAt.
  exact: (ler_wpM2r (normr_ge0 (pairing (delta (set_val x)) eta)) hPsiAt).
have hQ := @current_weak_limit_compact_bounds_representable R h2
  (n + 1) 0 setT hU (fun _ => Q) Q hWeak nu hNu hNuR hBounds.
exists hQ => A.
rewrite !current_open_ambient_variation_actual.
rewrite (@current_represented_original_variation R h2 n 0 setT hV
  mu hm hr xi hField Bcur hRep hB).
exact: (@current_weak_limit_compact_bounds_variation R h2
  (n + 1) 0 setT hU (fun _ => Q) Q hWeak nu hNu hNuR hBounds hQ
  (set_val @^-1` A)).
Qed.

End WithBoundaryRepresentation.

(** Source for [subgraph_mixed_variation_le_graph]: the mixed-coordinate
    variation comparison of Federer 4.5.9, p. 487, for locally
    Lipschitz f. The lower covector is the omitted-coordinate product
    in the book. The proof allows every constant lower covector eta. *)
Lemma subgraph_mixed_variation_le_graph :
  @subgraph_current_restriction R h2 n T f ->
  exists hB : repB Bcur, exists hQ : repX Q, forall A,
    (@CurrentOpenAmbientVariation.value R h2 (n + 1) 0 setT hU Q hQ A <=
    measure_pushforward g
      (@CurrentOpenAmbientVariation.value R h2 n 0 setT hV Bcur hB) A)%E.
Proof.
move=> hT; apply: subgraph_mixed_variation_le_graph_of_representation.
exact: (@subgraph_lipschitz_boundary_representation R h2 d f hLip T hT).
Qed.

(** Source for [subgraph_mixed_variation_projection]: the final
    projected mixed-coordinate comparison of Federer 4.5.9, p. 487,
    follows from the graph inequality and p composed with g = id. *)
Lemma subgraph_mixed_variation_projection :
  @subgraph_current_restriction R h2 n T f ->
  exists hB : repB Bcur, exists hQ : repX Q, forall A,
    (measure_pushforward p
      (@CurrentOpenAmbientVariation.value R h2 (n + 1) 0 setT hU Q hQ) A <=
    @CurrentOpenAmbientVariation.value R h2 n 0 setT hV Bcur hB A)%E.
Proof.
move=> hT; have [hB [hQ hCmp]] := subgraph_mixed_variation_le_graph hT.
exists hB, hQ => A.
have h := hCmp (p @^-1` A).
rewrite /measure_pushforward in h *.
have e : g @^-1` (p @^-1` A) = A.
  apply/seteqP; split=> x.
    change (A (p (g x)) -> A x).
    by rewrite subgraph_graph_projection.
  change (A x -> A (p (g x))).
  by rewrite subgraph_graph_projection.
by rewrite e in h.
Qed.

End SubgraphMixedContractionVariation.
