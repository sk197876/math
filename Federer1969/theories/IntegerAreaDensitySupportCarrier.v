(** Federer (1969), 4.1.28, p. 385:
    retain the original partial area density on
    a carrier contained in the actual current
    support. The original variation vanishes off
    that support; positive integer length makes
    its nonzero carrier there Hausdorff-null. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import CountablyMeasurableUP EuclideanClosedSupportTubeNorm ExtendedRealOrderTopology
  ModuleQuotient Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness InnerNormTopologyAdapters
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading ExteriorNorm
  AssociatedSubspace AlternatingPairing CurrentCoefficientNorms CurrentVectorCompleteness
  CurrentSimpleVectorEuclideanNorm CurrentDomain CurrentSpaces CurrentSupportGeometry
  CurrentIntegrationCriterion NormalisedCurrentSealed OpenCurrentDensityUP OpenSubspaceMeasure
  RectifiableCurrentCharacterisationUP RectifiableCarrierPartialDensityVariation
  CurrentCarriedAmbientDensityVariation CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws MeasurableRectifiableCarrierRadon EuclideanRadonNormPresentation
  PartialLoneRestrictedMeasure RectifiableSetUP HausdorffMeasure HausdorffClosedCoverAgreement
  FiniteMeasurableTangentRestriction MeasureApproximateTangentUP
  MeasureUP MeasureBasic MeasureSplit MeasureFiniteClosure MeasureRestriction
  MeasureRestrictionSupport MeasureAlmostUP MeasureAlmostBasic MeasureDensity
  MeasureDensityUP NonnegativeDensitySetLowerBound RealFiniteDensityIntegral
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP TopologicalBorel
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourcePostcomposition
  PartialFunctionExtensionUP PartialZeroExtension PartialZeroExtensionLaws
  PartialFunctionPreimages CountablyMeasurableFunctions MeasurableFunctionUP
  MeasurableRestrictionTransfer MeasureLpMembershipUP MeasureIntegralUP
  MeasureIntegralAlmostEquality RestrictedIntegralIdentity SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section IntegerAreaSupportCarrier.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation NT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation H := (@hausdorff_measure R IT m).
Local Notation hH := (@hausdorff_measure_is_measure R IT m).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation EN := (@exterior_norm R h2 X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable T : @current_space R h2 n U hU m.
Local Notation Support := (@current_support R h2 n U hU m T).
Hypothesis hCompact : @compact NT Support.
Variable W : set X.
Hypothesis hW : measure_measurable H W.
Hypothesis hRectW : @is_measure_m_rectifiable R IT H m W.
Hypothesis hWU : W `<=` U.
Local Notation gamma := (measure_restrict H W).
Local Notation hGamma := (measure_restrict_is_measure hH W).
Variable eta : partial_function X (real_norm_metric_space hVN).
Hypothesis hLp : is_measure_lp_function gamma 1%R eta.
Hypothesis hAction : forall phi : @current_test_space R h2 n U hU m,
  is_measure_integral gamma (partial_function_source_postcompose eta
    (fun x v => ((pairing v (@current_test_value R h2 n U hU m phi x))%:E : extended_real_line R)))
    (@current_value R h2 n U hU m T phi)%:E.
Hypothesis hGeometry : measure_almost_everywhere_on H W [set x | exists v : V,
  partial_function_graph eta x v /\ simple v /\
  (v!=0 -> exists q : nat, (0<q)%N /\ EN v=q%:R /\
    measure_approximate_tangent_cone hNX gamma m x=[set z | FedererSimple.T v z])].

(** Source for [integer_area_density_support_carrier]: the original
    area density has a measurable finite rectifiable
    carrier inside sptT, with its original partial
    values and all-test action retained, 4.1.28, p. 385. *)
Theorem integer_area_density_support_carrier :
  @is_integer_tangent_density_current R h2 n m U hU T.
Proof.
have [g [hExtension [hGLp [hField [hRep _]]]]] :=
  @rectifiable_carrier_partial_density_variation R h2 n m U hU W hW hRectW hWU eta T hLp hAction.
pose tau := @open_subspace_measure R NT U gamma.
pose hT : @is_integration_representable_current R h2 n m U hU T :=
  ex_intro _ tau (ex_intro _ (fun x : current_domain R n U => g (set_val x)) hRep).
pose Lambda := @CurrentOpenAmbientVariation.value R h2 n m U hU T hT.
have hLambda := @current_open_ambient_variation_measure R h2 n m U hU T hT.
have hRadon := @measurable_rectifiable_carrier_radon R n m W hW hRectW.
have hNormRadon := @euclidean_radon_norm_presentation R n gamma hGamma hRadon.
have hRegular := @radon_borel_regular R NT gamma hGamma hNormRadon.
have hFinite : (gamma setT< +oo)%E by rewrite /gamma /measure_restrict setIT; exact: hRectW.2.
have hCarried : gamma (~` U)=0%E.
  exact (@measure_restrict_outside_null R _ _ hH W (~` U)
    (fun x hOutside hInside => hOutside (@hWU x hInside))).
have hVariation := @current_carried_ambient_density_variation R h2 n m gamma hGamma g hGLp
  U hU hRegular hFinite hCarried T hRep hT hCompact.
change (Lambda=measure_with_density gamma (real_total_integrand (fun x => VN (g x)))) in hVariation.
have hDensity : is_measure_density gamma (real_total_integrand (fun x => VN (g x))) Lambda.
  rewrite hVariation; exact: measure_with_density_laws.
have hLambdaOff : Lambda (~` Support)=0%E :=
  @current_open_ambient_variation_carried R h2 n m U hU T hT.
pose Geometry : set X := [set x | simple (g x) /\
    (g x!=0 -> exists q : nat, (0<q)%N /\ EN (g x)=q%:R /\
      measure_approximate_tangent_cone hNX gamma m x=[set z | FedererSimple.T (g x) z])].
have hGGeometry : measure_almost_everywhere gamma Geometry.
  change (H (W `\` Geometry)=0%E).
  apply: (measure_null_subset hH _ hGeometry)=> x [hWX hNot].
  split; first exact: hWX.
  move=> [v [hV [hSimple hAt]]]; apply: hNot.
  have hgv := hExtension x v hV.
  split; first by rewrite hgv.
  by rewrite hgv.
pose Good := [set x | g x!=0 -> 1<=VN (g x)].
have hGood : measure_almost_everywhere gamma Good.
  apply: (measure_almost_everywhere_mono hGamma _ hGGeometry)=> x [hSimple hAt] hNonzero.
  have [q [hQ [hNorm _]]] := hAt hNonzero.
  rewrite (@current_simple_vector_euclidean_norm R h2 n m (g x) (fun _ => hSimple)) hNorm.
  by rewrite ler1n.
pose N := [set x | g x!=0] `&` W.
have hClosedZero : @closed (real_norm_metric_space hVN) [set y | y=(0:V)].
  apply: accessible_closed_set1; apply: hausdorff_accessible; exact: metric_hausdorff.
have hNLocal := @measurable_function_nonzero_locus R X (real_norm_metric_space hVN)
  gamma hGamma 0 (partial_function_total g) hClosedZero hGLp.2.1.1.
have hNonzeroLocus : partial_function_nonzero_locus (0:V) (partial_function_total g)=[set x | g x!=0].
  apply/seteqP; split=> x.
  - move=> [v [hV hNot]]; change (g x=v) in hV; apply/eqP; by rewrite hV.
  - move=> hNot; exists (g x); split; first reflexivity; by apply/eqP.
rewrite hNonzeroLocus in hNLocal.
have hN : measure_measurable H N :=
  @measurable_restriction_intersection_transfer R X H hH W [set x | g x!=0] hW hNLocal.
have hSupportInner : @compact IT Support :=
  (@inner_norm_compact_topology_iff R X (@euclidean_inner_product R n)
    (@euclidean_inner_productP R n) Support).2 hCompact.
have hSupportMeas : measure_measurable H Support.
  exact: (@borel_regular_borel_measurable R IT H hH (@hausdorff_measure_borel_regular R IT m)
    Support (closed_borel_set (compact_closed (@metric_hausdorff R IT) hSupportInner))).
pose E := N `\` Support.
pose EGood := E `&` Good.
have hEGoodNull : gamma EGood=0%E.
  have hNonnegative : forall x, (0<=(VN (g x))%:E)%E.
    move=> x; rewrite lee_fin; exact: real_seminorm_nonnegative hVN.1 _.
  have hLower := @nonnegative_density_set_lower_bound R X gamma Lambda hGamma
    (fun x => (VN (g x))%:E) EGood 1%R (real_finite_density_total_laws hDensity)
    hNonnegative (@ltr01 R).
  have hBound : (gamma EGood<=Lambda EGood)%E.
    have hLowerAt : forall x, EGood x -> (1%:E<=(VN (g x))%:E)%E.
      move=> x [[hNXPoint _] hGX]; rewrite lee_fin; exact: hGX hNXPoint.1.
    have h := hLower hLowerAt; by rewrite mul1e in h.
  have hUpper : (Lambda EGood<=Lambda (~` Support))%E.
    exact (@measure_mono R X Lambda hLambda EGood (~` Support)
      (fun x hx => hx.1.2)).
  rewrite hLambdaOff in hUpper.
  apply/eqP; rewrite eq_le; apply/andP; split.
  - exact (le_trans hBound hUpper).
  - exact (@measure_nonnegative R X gamma hGamma EGood).
have hENullLocal : gamma E=0%E.
  have hUnion : gamma (EGood `|` ~` Good)=0%E := measure_null_union hGamma hEGoodNull hGood.
  apply: (measure_null_subset hGamma _ hUnion)=> x hx.
  case: (pselect (Good x))=> hGX; first by left; split.
  by right.
have hEW : E `<=` W by move=> x [[_ hWX] _]; exact: hWX.
have hENull : H E=0%E.
  by rewrite -(@measure_restrict_subset_value R X H W E hEW).
pose B := N `&` Support.
have hB : measure_measurable H B := measure_measurable_intersection hH hN hSupportMeas.
have hBW : B `<=` W by move=> x [[_ hWX] _]; exact: hWX.
have hBSupport : B `<=` Support by move=> x [_ hx]; exact: hx.
have hRectB : @is_measure_m_rectifiable R IT H m B.
  split.
  - split; first exact: hRectW.1.1.
    have [S [hS hWS]] := hRectW.1.2; exists S; split; first exact: hS.
    apply: (measure_null_subset hH _ hWS)=> x [hBX hNot].
    split; first exact: hBW x hBX; exact: hNot.
  - exact: le_lt_trans (@measure_mono R X H hH B W hBW) hRectW.2.
have hRestricted : measure_restrict gamma B=measure_restrict H B.
  apply: funext=> A; change (H (W `&` (B `&` A))=H (B `&` A)).
  congr (H _); apply/seteqP; split=> x.
  - by move=> [_ hx].
  - move=> [hBX hAX]; split; first exact: hBW x hBX; by split.
have hBLocal : measure_measurable gamma B := @measure_restrict_measurable R X H W B hB.
have hBLp := @partial_lone_restricted_measure R X V VN hVN gamma hGamma B eta
  (@current_multivector_mass_separable R h2 n m) hBLocal hLp.
rewrite hRestricted in hBLp.
have hInW : measure_almost_everywhere gamma W.
  exact: (@measure_restrict_outside_null R X H hH W (~` W) (fun x hx => hx)).
have hSafe : measure_almost_everywhere gamma (~` E).
  by rewrite /measure_almost_everywhere setCK.
have hEtaDomain := measurable_function_domain hLp.2.1.1.
have hBoth := @measure_almost_everywhere_and R X gamma hGamma W _ hInW
  (@measure_almost_everywhere_and R X gamma hGamma (~` E) _ hSafe hEtaDomain).
have hBAction : forall phi : @current_test_space R h2 n U hU m,
    is_measure_integral (measure_restrict H B)
      (partial_function_source_postcompose eta (fun x v =>
        ((pairing v (@current_test_value R h2 n U hU m phi x))%:E : extended_real_line R)))
      (@current_value R h2 n U hU m T phi)%:E.
  move=> phi.
  pose F := partial_function_source_postcompose eta (fun x v =>
    ((pairing v (@current_test_value R h2 n U hU m phi x))%:E : extended_real_line R)).
  have hIntegral : is_measure_integral gamma (partial_function_zero_extension 0 B F)
      (@current_value R h2 n U hU m T phi)%:E.
    apply: (measure_integral_almost_equal hGamma (hAction phi)).
    apply: (measure_almost_everywhere_mono hGamma _ hBoth)=> x [hWX [hNotE [v hV]]].
    exists (pairing v (@current_test_value R h2 n U hU m phi x))%:E.
    split; first by exists v; split.
    apply/partial_function_zero_extension_graph; case: (pselect (B x))=> hBX.
    - left; split; first exact: hBX; by exists v; split.
    - have hVZero : v=0.
        case: (eqVneq v 0)=> [hZero|hNonzero]; first exact: hZero.
        have hGX : g x!=0 by rewrite (hExtension x v hV).
        have hSX : Support x.
          apply: contrapT=> hNotS; exact: hNotE (conj (conj hGX hWX) hNotS).
        exact: False_ind _ (hBX (conj (conj hGX hWX) hSX)).
      right; split; first exact: hBX.
      by rewrite hVZero (bil0l (@pairing_bilinear R X R^o m)).
  have hI := (@restricted_integral_zero_extension_iff R X gamma hGamma B F _ hBLocal).2 hIntegral.
  by rewrite hRestricted in hI.
have hTangent := @finite_measurable_subset_approximate_tangent_equal R m n W B
  hW hB hBW hRectW.2.
have hGeometryB : measure_almost_everywhere_on H B [set x | exists v : V, exists q : nat,
    partial_function_graph eta x v /\ simple v /\ (0<q)%N /\ EN v=q%:R /\
      measure_approximate_tangent_cone hNX (measure_restrict H B) m x=
        [set z | FedererSimple.T v z]].
  have hOld := (measure_almost_everywhere_on_implication H W _).1 hGeometry.
  have hNew := (measure_almost_everywhere_on_implication H B _).1 hTangent.
  apply: (measure_almost_everywhere_on_implication H B _).2.
  apply: (measure_almost_everywhere_mono hH _ (measure_almost_everywhere_and hH hOld hNew))
    => x [hOldX hNewX] hBX.
  have [v [hV [hSimple hAt]]] := hOldX (hBW x hBX).
  have hGX : g x != 0 := hBX.1.1.
  have hNonzero : v != 0 by rewrite -(hExtension x v hV).
  have [q [hQ [hNorm hCone]]] := hAt hNonzero.
  exists v,q; split; first exact: hV.
  split; first exact: hSimple.
  split; first exact: hQ.
  split; first exact: hNorm.
  exact: eq_trans (hNewX hBX) hCone.
exists B; split; first exact: hB.
split; first exact: hRectB.
split; first exact: hBSupport.
exists eta; split; first exact: hBLp.
by split.
Qed.
End IntegerAreaSupportCarrier.
