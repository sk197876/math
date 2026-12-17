(** Federer (1969), 4.5.15, p. 511. The exact combined
    mass measure of the compact top current and its
    boundary is Lebesgue measure weighted by the sum of
    the masses of their two densities. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness InnerNorm InnerMetric
  FiniteCoordinates ExteriorGrading FiniteExteriorPowers ExteriorDeterminant AlternatingPairing PairingLinear
  EuclideanTopCurrentMass CurrentCoefficientNorms CurrentSpaces CurrentBoundary
  CurrentDensityAction CurrentOpenDensityActionUP CurrentDensityUP CurrentIntegrationCriterion
  CurrentSupportGeometry CurrentTestSupportValueZero CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws CurrentFiniteMassRepresentation CurrentMassRepresentation
  NormalCurrentBoundary IntegralCurrentUnionInclusions NormalCurrentsUP SmoothCompactSet
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner EuclideanDistributionMeasureContext EuclideanRadonNormPresentation
  MeasureUP MeasureBasic MeasurePushforward MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralUniqueness MeasureSubsetIntegral MeasureDensity MeasureDensityUP LatticeL1ApproximationLaws
  BorelRegularMeasureUP BorelMeasureAgreement RadonBorelRegularity CountablyFiniteDensityBorel
  DensityCharacteristicIntegral ExtendedRealAddVariations ExtendedRealPartial
  MeasureFiniteRealSumIntegral RealTotalCharacteristicBounds SummableRealFunctionUP
  MeasurableFunctionUP PartialZeroExtension TopologicalBorel
  NormalTopCoefficient SliceTopComposition SliceHolderNormalVariation SliceHolderSubsetArithmetic
  SubgraphCriticalDensityVariation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphMorreyVariation.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable j : nat.
Local Notation n := j.+1.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation XT := (real_norm_metric_space hN).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) => @norm_full_domain_interior R X N x).
Local Notation hU := (@normal_top_base_interior R n).
Local Notation C d := (@current_space R h2 n Full hU d).
Local Notation bd := (@current_boundary R h2 n j Full hU).
Local Notation rep d := (@is_integration_representable_current R h2 n d Full hU).
Local Notation amb d P hP := (@CurrentOpenAmbientVariation.value R h2 n d Full hU P hP).
Local Notation VN d := (@current_vector_mass R h2 n d).
Variable K : smooth_compact_set hN Full.
Variable T : C n.
Variable f : X -> R.
Variable w : X -> exterior_power X j.
Local Notation fTop := (fun x : X => f x *: top).
Local Notation g := (fun x : X => `|f x| + VN j (w x)).
Local Notation nm := (measure_with_density Leb (real_total_integrand g)).
Local Notation Id := (fun x : X => x).
Local Notation hId := (@slice_top_inclusion_lipschitz R n Full).

(** Source for [subgraph_morrey_normal_supported]:
    compact support and local normality give normality
    in Federer 4.1.7, p. 358. The density action of
    4.1.7, p. 356, vanishes on tests supported off K. *)
Local Lemma subgraph_morrey_normal_supported
    (hTop : rep n T) (hBd : rep j (bd T)) :
  (forall x, ~ smooth_compact_carrier K x -> f x = 0) ->
  @is_open_current_density_action R h2 n n Full hU Leb fTop T ->
  @normal_currents_supported_in R h2 n Full hU n K T.
Proof.
move=> hOff hAct.
have hSupport : @current_support R h2 n Full hU n T `<=` smooth_compact_carrier K.
  apply: (current_support_compact_criterion K T).2=> psi hPsi.
  have hZero : (fun x => pairing (fTop x) (@current_test_value R h2 n Full hU n psi x)) =
      (fun _ : X => (0 : R)).
    apply: funext=> x; case: (pselect (smooth_compact_carrier K x))=> hx.
    - have hOut : ~ (Full `&` ~` smooth_compact_carrier K) x by move=> [_ h]; exact: h hx.
      by rewrite (@current_test_value_outside_support_bound R h2 n n Full hU psi _ hPsi x hOut)
        -pairing_rightE linear0.
    - by rewrite (hOff x hx) scale0r -pairing_leftE linear0.
  have h := hAct psi.
  rewrite hZero in h.
  have e := measure_integral_unique h (real_total_zero_integral hm).
  exact: (congr1 (@fine R) e).
split; last exact hSupport.
split; first exact: (conj hTop hBd).
exact (@current_support_compact_bound R h2 n n Full hU K T hSupport).
Qed.

(** Source for [subgraph_morrey_variation_from_densities]:
    the mass representation in Federer 4.1.7, p. 358,
    applied to the two densities occurring in 4.5.15,
    p. 511. On Borel sets the integrals add by 2.4.4(4),
    p. 82, and 2.4.10, p. 85. Borel regularity then
    gives equality on arbitrary subsets by 2.2.3, pp. 61–62. *)
Theorem subgraph_morrey_variation_from_densities :
  (forall x, ~ smooth_compact_carrier K x -> f x = 0) ->
  @is_locally_integrable_current_density R h2 n n Leb fTop ->
  @is_open_current_density_action R h2 n n Full hU Leb fTop T ->
  @is_locally_integrable_current_density R h2 n j Leb w ->
  @is_open_current_density_action R h2 n j Full hU Leb w (bd T) ->
  is_measure_measurable_function Leb (real_total_integrand g) ->
  exists hT : @normal_currents_supported_in R h2 n Full hU n K T,
    @slice_holder_normal_variation R h2 n n j Full hU T hT.1 Id = nm.
Proof.
move=> hOff hField hAct hW hBoundary hG.
have [hTop hTopInt] := @subgraph_critical_density_variation_integral R h2 n n
  fTop T hField hAct.
have [hBd hBdInt] := @subgraph_critical_density_variation_integral R h2 n j
  w (bd T) hW hBoundary.
pose hT := subgraph_morrey_normal_supported hTop hBd hOff hAct.
exists hT.
pose mu := @slice_holder_normal_variation R h2 n n j Full hU T hT.1 Id.
have [hMu [hMuB _]] := @slice_holder_normal_variation_laws R h2 n n j Full hU
  T hT.1 Id hId K hT.2.
have hg x : 0 <= g x :=
  addr_ge0 (normr_ge0 _) (real_seminorm_nonnegative (@current_vector_mass_real_norm R h2 n j).1 (w x)).
have hNonneg := @real_total_nonnegative_almost R XT Leb hm g hg.
have hNm := measure_with_density_is_measure hm hNonneg.
have hLebR := euclidean_radon_norm_presentation hm (@euclidean_lebesgue_radon R n).
have hLebB := @radon_borel_regular R XT Leb hm hLebR.
have hDensity := measure_with_density_laws Leb (real_total_integrand g).
have hNmB := @countably_finite_density_borel_regular R XT Leb nm
  (real_total_integrand g) hm hLebB (euclidean_lebesgue_countably_measurable R n)
  hDensity hG hNonneg.
apply: (@borel_regular_measures_agree R XT mu nm hMu hNm hMuB hNmB)=> A hA.
have hB := @borel_regular_borel_measurable R XT Leb hm hLebB A hA.
have eTop : (fun x => VN n (fTop x)) = (fun x => `|f x|).
  by apply: funext=> x; rewrite (real_seminorm_scale (@current_vector_mass_real_norm R h2 n n).1)
    euclidean_top_current_vector_mass_one mulr1.
rewrite eTop in hTopInt.
have hTop0 := measure_nonnegative (current_open_ambient_variation_measure hTop) A.
have hBd0 := measure_nonnegative (current_open_ambient_variation_measure hBd) A.
have hIntegral := @slice_holder_subset_add R XT Leb hm A
  (real_total_integrand (fun x => `|f x|)) (real_total_integrand (fun x => VN j (w x)))
  (amb n T hTop A) (amb j (bd T) hBd A) (hTopInt A hB) (hBdInt A hB)
  (ge0_adde_def hTop0 hBd0).
have hSum : is_measure_subset_integral Leb A (real_total_integrand g)
    (amb n T hTop A+amb j (bd T) hBd A)%E.
  apply: (measure_integral_graph_equivalent _ hIntegral)=> x z.
  rewrite !partial_function_zero_extension_graph.
  by rewrite (real_total_sum_embedding_graph (fun t => `|f t|) (fun t => VN j (w t))).
have hD := @measurable_density_subset_integral R XT Leb nm hm (real_total_integrand g)
  A hDensity hNonneg hG hB.
have e := measure_integral_unique hSum hD.
rewrite -e !current_open_ambient_variation_actual /mu /slice_holder_normal_variation /measure_pushforward.
have pTop : @current_finite_mass_representation R h2 n n Full hU T
    ((@normal_current_is_flat_finite_mass R h2 n n Full hU T hT.1).2) = hTop
  by exact: Prop_irrelevance.
have pBd : @current_finite_mass_representation R h2 n j Full hU (bd T)
    ((@normal_current_is_flat_finite_mass R h2 n j Full hU (bd T)
      (@normal_current_boundary R h2 n Full hU j T hT.1)).2) = hBd
  by exact: Prop_irrelevance.
by rewrite pTop pBd.
Qed.
End SubgraphMorreyVariation.
