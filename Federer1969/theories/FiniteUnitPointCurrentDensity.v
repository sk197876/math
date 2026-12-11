(** Zero-degree extension check for Federer (1969),
    4.1.28(4), pp. 384–385. Two distinct
    positive unit Diracs have the literal
    unit density on their finite carrier.
    The tangent clause uses the project's
    existing zero-degree extension; the original
    3.2.16 definition starts at positive degree. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient ExtendedRealOrderTopology
  Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading ExteriorPowers ExteriorNorm SimpleZeroDegree AssociatedSubspace
  AlternatingPairing CurrentCoefficientNorms CurrentSimpleVectorEuclideanNorm
  CurrentZeroDegreeExteriorLaws CurrentDiracDensity CurrentDirac CurrentSpaces
  CurrentPointEvaluation DiracCurrentBounds CurrentSupportGeometry SmoothCompactSet
  RectifiableCurrentCharacterisationUP IntegerAreaDensitySupportCarrier
  FiniteZeroHausdorffPointData HausdorffMeasure HausdorffCountingMeasure CountingPair
  FiniteHausdorffZeroRectifiability RectifiableSetUP MeasureUP MeasureRestriction
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureVectorIntegralUP MeasureLpMembershipUP
  FiniteMeasureVectorConstant PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourcePostcomposition SummableRealFunctionUP MeasureAlmostUP MeasureAlmostBasic
  MeasureApproximateTangentUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [distinct_unit_point_pair_integer_zero_extension]:
    this actual two-point current satisfies the
    literal zero-extension of condition (4).
    The conclusion concerns an extension boundary,
    not an assertion that the printed
    approximate-tangent definition includes degree zero.
    Degree-zero comparison with Federer 4.1.28(4), pp. 384–385. *)
Theorem distinct_unit_point_pair_integer_zero_extension
    (R : realType) (h2 : (1+1:R)!=0) n (a b : R_n R n) :
  a!=b ->
  let U := fun _ : R_n R n => True in
  let hU := fun (x : R_n R n) (_ : True) => norm_full_domain_interior
    (inner_norm (@euclidean_inner_productP R n)) x in
  let T := @dirac_current R h2 n U hU a+@dirac_current R h2 n U hU b in
  @compact (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
    (@current_support R h2 n U hU 0%N T) /\
  @is_integer_tangent_density_current R h2 n 0%N U hU T.
Proof.
move=> hAB U hU T.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose XT := real_norm_metric_space hNX.
pose IT := inner_metric_space (@euclidean_inner_productP R n).
pose H := @hausdorff_measure R IT 0%N.
pose hH := @hausdorff_measure_is_measure R IT 0%N.
pose V := exterior_power X 0%N.
pose VN := @current_vector_mass R h2 n 0%N.
pose hVN := @current_vector_mass_real_norm R h2 n 0%N.
pose unit := @current_scalar_multivector_unit R n.
pose B := [set a] `|` [set b].
pose gamma := measure_restrict H B.
have hGamma : is_measure gamma := measure_restrict_is_measure hH B.
have hB : measure_measurable H B := @hausdorff_zero_every_set_measurable R IT B.
have hTotal : gamma setT=(2:R)%:E.
  by rewrite /gamma /measure_restrict setIT /H hausdorff_zero_counting_measure
    (@counting_measure_distinct_pair R IT a b hAB).
have hFinite : (H B< +oo)%E.
  have h := hTotal; rewrite /gamma /measure_restrict setIT in h.
  by rewrite h ltry.
have hRect := @finite_hausdorff_zero_rectifiable R IT B hFinite.
pose K := @Build_smooth_compact_set R X NX hNX U B (fun _ _ => Logic.I)
  (@compactU XT [set a] [set b] (@compact_set1 XT a) (@compact_set1 XT b)).
have hSupport : @current_support R h2 n U hU 0%N T `<=` B.
  have hA : @current_support R h2 n U hU 0%N (@dirac_current R h2 n U hU a)
      `<=` smooth_compact_carrier K.
    move=> x hx; left; exact: (@dirac_current_support_subset R h2 n U hU a Logic.I x hx).
  have hBPoint : @current_support R h2 n U hU 0%N (@dirac_current R h2 n U hU b)
      `<=` smooth_compact_carrier K.
    move=> x hx; right; exact: (@dirac_current_support_subset R h2 n U hU b Logic.I x hx).
  have h := @current_support_linear_subset R h2 n 0%N U hU K 1
    (@dirac_current R h2 n U hU a) (@dirac_current R h2 n U hU b) hA hBPoint.
  by rewrite scale1r in h.
have hCompact := @current_support_compact_bound R h2 n 0%N U hU K T hSupport.
split; first exact: hCompact.
pose eta := partial_function_total (fun _ : X => (unit : real_norm_metric_space hVN)).
have hLp : is_measure_lp_function gamma 1%R eta.
  exact: (@finite_measure_vector_constant_integral R X V VN hVN gamma hGamma
    2 unit hTotal).1.
have hAction : forall phi : @current_test_space R h2 n U hU 0%N,
    is_measure_integral gamma (partial_function_source_postcompose eta
      (fun x v => ((pairing v (@current_test_value R h2 n U hU 0%N phi x))%:E : extended_real_line R)))
      (@current_value R h2 n U hU 0%N T phi)%:E.
  move=> phi.
  pose f x := pairing unit (@current_test_value R h2 n U hU 0%N phi x).
  have hI := @hausdorff_zero_distinct_pair_integral R IT a b f hAB.
  have hValue : @current_value R h2 n U hU 0%N T phi=f a+f b.
    pose E := @current_point_evaluation R h2 n 0%N U hU phi.
    change (E T=f a+f b).
    rewrite /T (linD (hom_linear E)) /E !current_point_evaluation_values !dirac_current_evaluation.
    by rewrite /f /unit !current_scalar_multivector_unit_pairing.
  rewrite hValue.
  apply: (measure_integral_graph_equivalent _ hI)=> x z.
  rewrite real_total_integrand_graph.
  split.
  - move=> hZ; exists unit; by split.
  - move=> [v [hV hZ]]; change (unit = v) in hV.
    rewrite /f hV; exact hZ.
have hTan := @finite_zero_carrier_unit_tangent R h2 n B hB hRect.
have hSimple : simple unit := (simple_zero_iff unit).2 erefl.
have hNorm : exterior_norm h2 (@euclidean_inner_productP R n) unit= 1.
  rewrite -(@current_simple_vector_euclidean_norm R h2 n 0%N unit (fun _ => hSimple)).
  by rewrite /unit /current_scalar_multivector_unit current_vector_mass_zeroth_scalar normr1.
have hGeometry : measure_almost_everywhere_on H B [set x | exists v : V,
    partial_function_graph eta x v /\ simple v /\
    (v!=0 -> exists q : nat, (0<q)%N /\ exterior_norm h2 (@euclidean_inner_productP R n) v=q%:R /\
      measure_approximate_tangent_cone hNX gamma 0%N x=[set z | FedererSimple.T v z])].
  have hOriginal := (measure_almost_everywhere_on_implication H B _).1 hTan.
  apply: (measure_almost_everywhere_on_implication H B _).2.
  apply: (measure_almost_everywhere_mono hH _ hOriginal)=> x hX hBX.
  exists unit; split; first reflexivity; split; first exact: hSimple.
  move=> _; exists 1%N; split; first by [].
  split; first exact: hNorm; exact: hX hBX.
exact: (@integer_area_density_support_carrier R h2 n 0%N U hU T hCompact B hB hRect
  (fun _ _ => Logic.I) eta hLp hAction hGeometry).
Qed.
