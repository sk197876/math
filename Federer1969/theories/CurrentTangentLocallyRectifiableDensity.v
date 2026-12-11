(** Federer (1969), 4.3.17(1), pp. 457–458. The actual density
    description in 4.1.28 passes to a locally rectifiable current
    through its compact rectifiable neighbourhood germs. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology functions.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric InnerNormTopologyAdapters HilbertFormCompactness
  EuclideanLebesgueHaar CurrentDomain CurrentSpaces CurrentSupportGeometry
  CurrentWholeSupportClosed CurrentIntegrationCriterion
  CurrentFiniteMassRepresentation CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  AdmissibleDeformationRectifiableRestriction
  AdmissibleDeformationRectifiableLocal
  RectifiableIntegerTangentEquivalence IntegerTangentDensityActualVariation
  NuRepresentativeHausdorffAmplitude MetricDensities
  MetricDensityNumericalBounds
  MeasureDensityTransfer SummableRealFunctionUP
  HausdorffMeasure HausdorffClosedCoverAgreement PartialFunctionUP
  PartialFunctionExtensionality PartialZeroExtension ExtendedRealOrderTopology
  PartialExtendedOrderLoci MeasureUP MeasureBasic MeasureRestriction
  MeasureDensityUP MeasureDensity MeasureIntegralBounds MeasureSubsetIntegral
  MeasureAlmostUP
  MeasureAlmostBasic MeasureAlmostOnCover MeasureDisjointLocalAgreement
  BorelPartition BorelSubordinatePartition TopologicalBorel
  CountableBaseLindelof BorelRegularMeasureUP RadonBorelRegularity
  MeasurableBorelFamily IsotropyGroupTopology PushforwardMeasurableSets
  CurrentTangentLocalMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentLocallyRectifiableDensity.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation Rect := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation LocalRect := (@is_locally_rectifiable_current R h2 n Full
  hFull m).
Local Notation Rep := (@is_integration_representable_current R h2 n m
  Full hFull).
Local Notation G T hT := (@CurrentOpenAmbientVariation.value
  R h2 n m Full hFull T hT).
Local Notation H := (@hausdorff_measure R IT m).
Local Notation theta mu := (@metric_density R XT m mu).

(** Source for [current_tangent_local_density_graph]: genuine
    agreement of metric density on the compact rectifiable germs
    used in 4.3.17(1), p. 458. *)
Lemma current_tangent_local_density_graph (T Q : C) (hT : Rep T)
    (hQ : Rep Q) (W : set XT) :
  open W -> W `<=` ~` spt (T - Q) ->
  forall x y, W x ->
    (partial_function_graph (theta (G T hT)) x y <->
      partial_function_graph (theta (G Q hQ)) x y).
Proof.
move=> hW hGerm x y hx.
have e : measure_restrict (G T hT) W = measure_restrict (G Q hQ) W.
  apply: funext=> A; rewrite /measure_restrict; symmetry.
  exact: (@current_tangent_germ_variation R h2 n m hFull T Q hT hQ
    (W `&` A) (fun z hz => hGerm z hz.1)).
rewrite -(@metric_density_open_restrict_graph R XT m (G T hT) W x y hW hx).
rewrite e.
exact: (@metric_density_open_restrict_graph R XT m (G Q hQ) W x y hW hx).
Qed.

(** Source for [current_tangent_locally_rectifiable_density_all]:
    the actual 4.1.28 density formula applied locally in 4.3.17(1),
    p. 458. Equality tests arbitrary ambient sets. *)
Theorem current_tangent_locally_rectifiable_density_all
    (T : C) (hT : Rep T) : LocalRect T ->
  G T hT = measure_with_density H (theta (G T hT)).
Proof.
move=> hTR.
pose mu := G T hT.
pose nu := measure_with_density H (theta mu).
have hMu := @current_open_ambient_variation_measure R h2 n m Full hFull T hT.
have hH := @hausdorff_measure_is_measure R IT m.
pose F := [set W : set IT | open W /\
  exists Q : C, Rect Q /\ W `<=` ~` spt (T - Q)].
have hCover : (@setT IT) `<=` \bigcup_(W in F) W.
  move=> x _; have [Q [hQR hx]] := @hTR x Logic.I.
  pose W := ~` spt (T - Q).
  exists W; last exact hx.
  split; last by exists Q; split.
  apply: (inner_norm_openP (@euclidean_inner_productP R n) W).2.
  exact: closed_openC (@current_whole_support_closed R h2 n m hFull (T-Q)).
have [U hU] := euclidean_countable_open_base R n.
have [D [hDF [hD hDCover]]] := @countable_base_open_subcover IT U setT F hU
  (fun W hW => hW.1) hCover.
have hLocal (W : set IT) : D W ->
    measure_almost_everywhere_on H W
      (partial_extended_nonnegative_locus (theta mu)) /\
    forall A, A `<=` W -> mu A = nu A.
  move=> hWD; have [hW [Q [hQR hQW]]] := hDF W hWD.
  have hWO := (inner_norm_openP (@euclidean_inner_productP R n) W).1 hW.
  have hQ := current_finite_mass_representation
    (rectifiable_current_is_flat_finite_mass hQR).2.
  have hGraph := @current_tangent_local_density_graph T Q hT hQ W hWO hQW.
  have [B [k [_ [_ [eVariation hDensity]]]]] :=
    @nu_rectifiable_integer_amplitude R h2 n m Full hFull Q hQ hQR.
  split.
  - apply: (measure_null_subset hH _ hDensity)=> x [hx hBad] hK.
    apply: hBad; exists ((k x)%:R)%:E; split.
    - exact: (hGraph x _ hx).2 hK.
    by rewrite lee_fin ler0n.
  move=> A hAW.
  pose f := @real_total_integrand R X (fun x => (k x)%:R).
  have hDensityLaw : is_measure_density H f (G Q hQ).
    rewrite eVariation; exact: measure_with_density_laws.
  have hEq : measure_almost_equal H f (theta (G Q hQ)).
    apply: (@measure_almost_everywhere_mono R IT H hH _ _ _ hDensity)=> x hx.
    exists ((k x)%:R)%:E; split; last exact hx.
    by rewrite real_total_integrand_graph.
  have hD' := @measure_density_almost_equal R IT H (G Q hQ) hH _ _ hDensityLaw
    hEq.
  have hDensityAt : G Q hQ = measure_with_density H (theta (G Q hQ)).
    apply: funext=> S.
    exact: (@measure_density_unique R IT H _ _ _ hD' (measure_with_density_laws
      H _) S).
  rewrite /mu -(@current_tangent_germ_variation R h2 n m hFull T Q hT hQ
    A (fun x hx => hQW x (hAW x hx))) hDensityAt.
  rewrite /nu (measure_with_density_laws H _ A)
    (measure_with_density_laws H _ A) /measure_subset_upper_integral.
  congr (measure_upper_integral H _).
  apply: partial_function_graph_extensionality=> x y.
  case: (pselect (A x))=> hx.
    by rewrite !(partial_function_zero_extension_on _ _ _ hx)
      (hGraph x y (hAW x hx)).
  by rewrite !(partial_function_zero_extension_off _ _ _ hx).
have hWhole : (\bigcup_(W in D) W) = (@setT IT).
  apply/seteqP; by split=> // x _; exact: hDCover.
have hNonneg : measure_almost_everywhere H
    (partial_extended_nonnegative_locus (theta mu)).
  rewrite /measure_almost_everywhere -setTD.
  change (measure_almost_everywhere_on H setT
    (partial_extended_nonnegative_locus (theta mu))).
  apply: (@measure_almost_on_countable_cover R IT _ H setT D (fun W => W)
    _ hH hD _ (fun W hW => (hLocal W hW).1)).
  by rewrite hWhole setDv (measure_empty hH).
have hNu := @measure_with_density_is_measure R IT H hH (theta mu) hNonneg.
have hBorel B (hB : @borel_set IT B) :
    measure_measurable mu B /\ measure_measurable nu B.
  split; last exact: (@measure_with_density_measurable R IT H hH
    (theta mu) B hNonneg (@borel_regular_borel_measurable R IT H hH
      (@hausdorff_measure_borel_regular R IT m) B hB)).
  apply: (@open_measurable_implies_borel_measurable R IT mu hMu _ B hB).
  move=> W hW; rewrite /mu current_open_ambient_variation_actual.
  apply: pushforward_measurable_from_preimage.
  have hRep := normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m Full hFull T hT).
  have hRad := radon_borel_regular (distribution_representation_measure hRep)
    (distribution_representation_radon hRep).
  apply: (borel_regular_open_measurable hRad).
  apply: ((continuousP (@set_val XT Full)).1
    (@set_type_val_continuous XT Full)).
  exact: (inner_norm_openP (@euclidean_inner_productP R n) W).1 hW.
have [P [hP hSub]] := borel_countable_cover_subordinate_partition
  (open_borel_set (@openT IT)) hD
  (fun W hW => open_borel_set (hDF W hW).1) hDCover.
apply: (@measure_disjoint_local_agreement R IT _ mu nu hMu hNu P
  (fun B => B) (borel_partition_countable hP)).
- move=> B hB; exact: hBorel B (borel_partition_members hP hB).
- move=> B E hB hE hBE x hx hx'.
  have hNE : B <> E by move=> e; move: hBE; rewrite e eqxx.
  have h := @borel_partition_disjoint IT setT P hP B E hB hE hNE.
  have hX : (B `&` E) x by split.
  by rewrite h in hX.
- rewrite (borel_partition_union hP) setCT.
  exact: measure_empty hMu.
- rewrite (borel_partition_union hP) setCT.
  exact: measure_empty hNu.
move=> B hB.
have [_ [W [hW hBW]]] := hSub B hB.
apply: funext=> A; rewrite /measure_restrict.
exact: (hLocal W hW).2 (B `&` A) (fun x hx => hBW x hx.1).
Qed.
(** Source for [current_tangent_locally_rectifiable_density]: the
    positive-dimensional form of the same original density description. *)
Corollary current_tangent_locally_rectifiable_density (hm : (0 < m)%N)
    (T : C) (hT : Rep T) : LocalRect T ->
  G T hT = measure_with_density H (theta (G T hT)).
Proof. exact: current_tangent_locally_rectifiable_density_all. Qed.
End CurrentTangentLocallyRectifiableDensity.
