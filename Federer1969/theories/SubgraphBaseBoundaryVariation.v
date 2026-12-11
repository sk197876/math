(** Federer (1969), 4.5.9, p. 487. The variation of the base boundary is
    Lebesgue measure weighted by the mass of its projected graph density. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading ExteriorMaps AlternatingPairing
  PairingLinear OneCovectorInterior SmoothCompactSet LipschitzUP
  CurrentDomain CurrentSpaces CurrentBoundary
  CurrentDensityUP CurrentDensityAction DistributionIntegralFieldUP
  CurrentWeakDensityScale CurrentDensityNormMeasurable
  CurrentCoefficientNorms CurrentIntegrationCriterion
  DistributionIntegrationRepresentationUP CurrentLebesgueDensityOpenRestriction
  CurrentOpenRestriction CurrentOpenRestrictionIdentity OpenCurrentDensityUP
  CurrentRepresentedDensityVariation NormalisedCurrentSealed
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentAmbientVariation EuclideanLebesgueDimensions EuclideanFullDomainMeasure
  EuclideanLebesgueCompactInner EuclideanRadonNormPresentation
  MeasureUP MeasureDensity MeasurePushforward MeasurableFunctionUP
  MeasureDensityUP MeasureIntegralUP MeasureIntegralUniqueness
  DensityCharacteristicIntegral CountablyFiniteDensityBorel
  BorelRegularMeasureUP BorelMeasureAgreement RadonBorelRegularity
  RadonMeasureUP TopologicalBorel RealTotalCharacteristicBounds
  InjectiveSubsetIntegralTransport PushforwardMeasurabilityTransfer
  CovariantMeasureImage
  PartialFunctionUP PartialFunctionPrecomposition PartialFunctionExtensionality
  SummableRealFunctionUP SummableRealArithmetic
  NormalTopSlab NormalTopForms NormalTopCoefficient SubgraphCurrentStatement
  SubgraphGraphOrientation SubgraphBaseBoundaryAction
  SubgraphVerticalDensityFunction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphBaseBoundaryVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation hFull := (fun (x : Z) (_ : True) =>
  norm_full_domain_interior NZ x).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation ST := (current_domain R n setT).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation rep := (@is_integration_representable_current R h2 n d setT hV).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation mu := (@euclidean_full_domain_measure R n).
Local Notation VN := (@current_vector_mass R h2 n d).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n d).
Local Notation p := (@normal_top_projection R n).
Local Notation last := (@normal_top_last_covector R n).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation delta x := (exterior_power_map (hom_as_linear p) d
  (positive_one_covector_interior h2 (subgraph_graph_orientation f x) last)).
Local Notation xi := (fun x : Z => - delta x).
Local Notation xiU := (fun x : ST => xi (set_val x)).
Local Notation D := (fun x : Z => VN (delta x)).
Local Notation DU := (fun x : ST => D (set_val x)).
Local Notation gamma := (measure_with_density Leb (real_total_integrand D)).
Local Notation muD := (measure_with_density mu (real_total_integrand DU)).

(** Source for [subgraph_boundary_negative_density]: the coefficient of
    the base boundary has the opposite sign from the projected graph
    contraction in Federer 4.5.9, p. 487. The sign preserves local norm
    integrability in 4.1.7, p. 356. Supporting lemma. *)
Local Lemma subgraph_boundary_negative_density :
  @is_locally_integrable_current_density R h2 n d Leb xi.
Proof.
have hD := @subgraph_vertical_projected_density R h2 d f hLip.
have eXi : xi = (fun x : Z => (-1) *: delta x).
  by apply: funext => x; rewrite scaleN1r.
constructor.
  rewrite eXi.
  exact: (@current_weak_density_scale_measurable R h2 n d Z Leb
    (euclidean_lebesgue_is_measure R n) (fun x => delta x) (-1)
    (integrable_dual_field_weak_measurable hD)).
move=> K; have [b hb] := integrable_dual_field_local_norm hD K.
exists b; rewrite (_ : (fun x : Z => if pselect (smooth_compact_carrier K x)
    then VN (- delta x) else 0) =
  (fun x : Z => if pselect (smooth_compact_carrier K x)
    then VN (delta x) else 0)); first exact: hb.
by apply: funext => x; rewrite (real_seminorm_negate hVN.1).
Qed.

(** Source for [subgraph_lipschitz_boundary_representation]: the
    projected last-coordinate contraction has pairing density opposite
    to that of the base boundary in Federer 4.5.9, p. 487. Convert the
    all-test action via the original density representation in 4.1.7,
    p. 356. Supporting lemma. *)
Lemma subgraph_lipschitz_boundary_representation (T : C) :
  @subgraph_current_restriction R h2 n T f ->
  @is_current_integration_representation R h2 n d setT hV (bd T) mu xiU.
Proof.
move=> hT.
have hFromAction (hI : forall x : Z, setT x ->
    norm_domain_interior NZ setT x)
    (P : @current_space R h2 n setT hI d) :
    (forall phi : @current_test_space R h2 n setT hI d,
      is_measure_integral Leb (real_total_integrand
        (fun x => pairing (xi x)
          (@current_test_value R h2 n setT hI d phi x)))
        (@current_value R h2 n setT hI d P phi)%:E) ->
    @is_current_integration_representation R h2 n d setT hI P mu xiU.
  have eI : hI = hFull by exact: Prop_irrelevance.
  move: P; rewrite eI => P hP.
  have hR := @current_lebesgue_density_open_action R h2 n d setT hFull xi
    subgraph_boundary_negative_density P hP.
  by rewrite current_open_restriction_identity in hR.
apply: (hFromAction hV (bd T)) => psi.
have hA := @subgraph_lipschitz_boundary_density_action R h2 d f hLip T hT psi.
have hs := real_total_integral_scale (euclidean_lebesgue_is_measure R n)
  (-1) hA.
have e : (fun x : Z => -1 * pairing (delta x)
    (@current_test_value R h2 n setT hV d psi x)) =
    (fun x : Z => pairing (xi x)
      (@current_test_value R h2 n setT hV d psi x)).
  apply: funext => x.
  by rewrite mulN1r -!pairing_leftE linearN.
by rewrite e mulN1r opprK in hs.
Qed.

(** Source for [subgraph_lipschitz_boundary_variation]: the variation of
    the base boundary in Federer 4.5.9, p. 487, is the density measure
    given by the mass of the projected graph contraction, by the
    original variation law of 4.1.7, p. 358. Supporting lemma. *)
Lemma subgraph_lipschitz_boundary_variation (T : C) (hB : rep (bd T)) :
  @subgraph_current_restriction R h2 n T f ->
  @NormalisedCurrent.measure R h2 n d setT hV (bd T) hB = muD.
Proof.
move=> hT.
have hR := subgraph_lipschitz_boundary_representation hT.
have hF : @is_locally_integrable_open_current_density R h2 n d setT mu xiU.
  exact: (conj (distribution_representation_weak_measurable hR)
    (distribution_representation_compact_norm hR)).
rewrite (@current_represented_original_variation R h2 n d setT hV mu
  (distribution_representation_measure hR)
  (distribution_representation_radon hR) xiU hF (bd T) hR hB).
congr (measure_with_density _ (real_total_integrand _)).
by apply: funext => x; rewrite (real_seminorm_negate hVN.1).
Qed.

(** Source for [subgraph_lipschitz_boundary_ambient_variation]: the
    ambient form of the base boundary variation used in Federer 4.5.9,
    p. 487. Transport the weighted measure by the canonical inclusion
    using 2.4.18, p. 90, and Borel regularity. Supporting lemma. *)
Lemma subgraph_lipschitz_boundary_ambient_variation (T : C)
    (hB : rep (bd T)) :
  @subgraph_current_restriction R h2 n T f ->
  @CurrentOpenAmbientVariation.value R h2 n d setT hV (bd T) hB = gamma.
Proof.
move=> hT.
have hNuR : is_radon_measure
    (@CurrentOpenAmbientVariation.value R h2 n d setT hV (bd T) hB).
  rewrite current_open_ambient_variation_actual.
  move: (bd T) hB => P hP.
  have eV : hV = hFull by exact: Prop_irrelevance.
  move: P hP; rewrite eV => P hP.
  exact: (current_ambient_variation_laws hP).2.
pose nu := @CurrentOpenAmbientVariation.value R h2 n d setT hV (bd T) hB.
have hNu := @current_open_ambient_variation_measure R h2 n d setT hV _ hB.
have hm := euclidean_lebesgue_is_measure R n.
have hPos x : 0 <= D x := real_seminorm_nonnegative hVN.1 _.
have hP := @real_total_nonnegative_almost R EZ Leb hm D hPos.
have hGamma := measure_with_density_is_measure hm hP.
have hField := @subgraph_vertical_projected_density R h2 d f hLip.
have hMeas := @current_density_mass_measurable R h2 n d EZ Leb hm
  (fun x => delta x) (integrable_dual_field_weak_measurable hField).
have hLebR := euclidean_radon_norm_presentation hm
  (@euclidean_lebesgue_radon R n).
have hLebB := @radon_borel_regular R EZ Leb hm hLebR.
have hGammaR := @countably_finite_density_borel_regular R EZ Leb gamma _ hm
  hLebB (euclidean_lebesgue_countably_measurable R n)
  (measure_with_density_laws Leb _) hMeas hP.
change (nu = gamma).
apply: (@borel_regular_measures_agree R EZ nu gamma hNu hGamma
  (@radon_borel_regular R EZ nu hNu hNuR) hGammaR) => B hBorel.
have hBare := @borel_regular_borel_measurable R EZ Leb hm hLebB B hBorel.
have hMu := (euclidean_full_domain_measure_laws R n).1.
have hVal : injective (@set_val EZ setT) by move=> u v; exact: val_inj.
have hPre : measure_measurable mu (set_val @^-1` B).
  apply: (@measure_pushforward_preimage_measurable R ST EZ set_val mu B hVal).
  by rewrite euclidean_full_domain_measure_ambient.
have hLocal := @current_lebesgue_density_open_field R h2 n d setT hV
  (fun x => delta x) hField.
have hMeasU := @current_density_mass_measurable R h2 n d ST mu hMu
  (fun x => delta (set_val x)) hLocal.1.
have hPU := @real_total_nonnegative_almost R ST mu hMu DU
  (fun x : ST => hPos (set_val x)).
have hI := measurable_density_subset_integral hMu
  (measure_with_density_laws mu _) hPU hMeasU hPre.
have hJ := measurable_density_subset_integral hm
  (measure_with_density_laws Leb _) hP hMeas hBare.
have hTrans := @injective_image_subset_integral_iff R ST EZ mu Leb hMu
  set_val B (real_total_integrand D) (muD (set_val @^-1` B))
  hVal (@euclidean_full_domain_measure_ambient R n).
have e : partial_function_precompose (@set_val EZ setT)
    (real_total_integrand D) = real_total_integrand DU.
  apply: partial_function_graph_extensionality => x a.
  exact: precompose_total_integrand_graph.
rewrite e in hTrans.
rewrite /nu current_open_ambient_variation_actual
  (subgraph_lipschitz_boundary_variation hB hT) /measure_pushforward.
exact: (measure_integral_unique (hTrans.2 hI) hJ).
Qed.

End SubgraphBaseBoundaryVariation.
