(** Federer (1969), 4.3.9 (2), pp. 445–446: project
    the contracted product, estimate its test action, and
    take the original variation on a positive scalar test. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormRegularity
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanOneCoordinate EuclideanBlockLinearMaps EuclideanHomOperator
  AlternatingForms AlternatingPairing ExteriorGrading ExteriorHomogeneousProducts
  CurrentDomain CurrentSpaces CurrentCartesianDomain CurrentCartesianDomainMapsSealed
  CurrentCartesianDomainMapsLaws CurrentHomotopyUP CurrentHomotopyDomain
  CurrentIntegrationCriterion CurrentMassBasic CurrentMassSealed NormalisedCurrentSealed
  CurrentMassRepresentation CurrentFiniteMassRepresentation CurrentCoefficientNorms CurrentZeroDegreeExteriorLaws
  CurrentMapDifferential TopologicalProductMaps
  CurrentDegreeTransport CurrentMassDegreeTransport
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  CurrentRadonSupport LipschitzUP FlatCurrentsUP FlatCurrentFinite SmoothCompactSet
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralComparison
  MeasureSubsetIntegral MeasureIntegralUniqueness RadonMeasureUP RadonCompactScalarIntegral
  PartialFunctionUP PartialFunctionBasic PartialExtendedOrderLoci MeasurableFunctionUP
  MeasurableIdentityCriterion MeasurableTotalBasic MeasurableRealEmbedding BorelFunctionBasic MeasureStepIntegralIdentification
  ScalarRemainderMeasurability SummableRealFunctionUP CompactSupportUniformBound
  LebesgueScalarMeasure RealMetricBackground CompactSupportFunctionUP FunctionLatticeUP
  MapSliceTopAction MapSliceCurrent MapSliceContinuity SliceTimeProducts SliceTimePairing
  SliceTimeTransverseAction SliceTimeComass SliceTimeWeightIntegration
  SliceTimeTestVariation SliceTimeProductMeasures SliceTimeDegreeTransport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceTimeVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N j p m : nat.
Hypothesis e : m = (j+p)%N.
Local Notation n := (j.+1).
Local Notation X := (R_n R N).
Local Notation Z := (R_n R N.+1).
Local Notation Y := (R_n R n).
Local Notation Nrm d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNrm d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation M d := (real_norm_metric_space (hNrm d)).
Local Notation A := (@current_homotopy_time_domain R setT).
Local Notation hA := (@current_homotopy_time_domain_open R setT (slice_time_full_interval R)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior (Nrm N) U x.
Local Notation V := (@current_homotopy_product_domain R N setT U).
Local Notation hV := (@current_cartesian_domain_open R 1 N A U hA hU).
Local Notation CT := (current_domain R N.+1 V).
Local Notation UT := (current_domain R N U).
Local Notation q := (@euclidean_last_block_map R 1 N).
Local Notation splitz := (@CartesianCurrentDomain.split R 1 N A U).
Local Notation qU z := (splitz z).2.
Local Notation CX d := (@current_space R h2 N U hU d).
Local Notation ZFlat d := (@is_flat_current R h2 N.+1 d V hV).
Local Notation repX d := (@is_integration_representable_current R h2 N d U hU).
Local Notation repZ d := (@is_integration_representable_current R h2 N.+1 d V hV).
Local Notation MX d := (@CurrentMass.value R h2 N d U hU).
Local Notation MZ d := (@CurrentMass.value R h2 N.+1 d V hV).
Local Notation KL := (positive_function_lattice (@compactly_supported_continuous_functions R UT)).
Local Notation WN d := (@current_vector_mass R h2 N d).
Local Notation hWN d := (@current_vector_mass_real_norm R h2 N d).
Variable h : Z -> Y.
Hypothesis hL : @is_locally_metric_lipschitz R (M N.+1) (M n) V h.
Hypothesis hh : norm_class_all_orders (hNrm N.+1) (hNrm n) V h.
Local Notation Dh z := (@current_map_differential R N.+1 n V h z).
Variable T : CX m.
Hypothesis hTF : @is_flat_current R h2 N m U hU T.
Hypothesis hTFin : (MX m T < +oo)%E.
Local Notation P0 := (slice_time_product T).
Local Notation eP := (slice_time_product_slice_degree e).
Local Notation P := (@current_degree_transport R h2 N.+1 V hV m.+1 (p+n) eP P0).
Let hTRep := @current_finite_mass_representation R h2 N m U hU T hTFin.
Let hP0Fin := @slice_time_product_finite_mass R h2 N m U hU T hTFin.
Let hP0Rep := @current_finite_mass_representation R h2 N.+1 m.+1 V hV P0 hP0Fin.
Let hPFin : (MZ (p+n) P < +oo)%E.
Proof. by rewrite current_mass_degree_transport. Qed.
Let hPRep := @current_finite_mass_representation R h2 N.+1 (p+n) V hV P hPFin.
Let hPF := @slice_time_flat_transport R h2 N.+1 V hV m.+1 (p+n) eP P0
  (@slice_time_product_flat R h2 N U hU m T hTF).
Local Notation mu := (@NormalisedCurrent.measure R h2 N.+1 (p+n) V hV P hPRep).
Local Notation mu0 := (@NormalisedCurrent.measure R h2 N.+1 m.+1 V hV P0 hP0Rep).
Local Notation xiT := (@NormalisedCurrent.auxiliary_density R h2 N m U hU T hTRep).
Let hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N.+1 (p+n) V hV P hPRep).
Let hm := distribution_representation_measure hBase.
Let hr := distribution_representation_radon hBase.
Variable phi : Y -> A_m Y R^o n.
Hypothesis hPhi : is_map_slice_bounded_baire_form h2 phi.
Local Notation S := (@map_slice_form_contraction R h2 N.+1 n p V hV h hL P hPF phi).
Local Notation coefficient z :=
  (@slice_time_transverse_coefficient R h2 N j p m e U hU h T hTRep phi z).
Local Notation w1 z := (WN p (coefficient z)).
Local Notation w2 z := (@slice_time_coarse_weight R h2 N j U h phi (set_val z)).
Local Notation Iterated g :=
  (@slice_time_iterated_scalar_integrand R h2 N m U hU T hTRep (real_total_integrand g)).
Local Notation TimeIntegral g a := (is_measure_subset_integral (@lebesgue_scalar_measure R)
  (`[0,1] : set (real_line_metric R)) (Iterated g) a%:E).

(** Source for [slice_time_contraction_supported_flat]: the
    contracted product in Federer 4.3.9 (2), p. 445, is flat
    by the bounded Baire contraction of 4.3.1, p. 436. *)
Lemma slice_time_contraction_supported_flat : ZFlat p S.
Proof.
have [K hK] := hPF.
exists K.
exact: (@federer_4_3_1_flat R h2 N.+1 n V hV h hL p K P hPF phi hPhi hK).
Qed.
Local Notation Q := (@slice_time_projected_current R h2 N U hU p S slice_time_contraction_supported_flat).
Local Notation var hQ := (@NormalisedCurrent.measure R h2 N p U hU Q hQ).

(** Source for [slice_time_weight_order]: the final pointwise
    estimate in Federer 4.3.9 (2), p. 446. The original
    normalized orientation has mass at most one by 4.1.7,
    pp. 357–358. *)
Lemma slice_time_weight_order z : w1 z <= w2 z.
Proof.
have hUnit := normalised_distribution_density_unit_bound
  (@NormalisedCurrent.laws R h2 N m U hU T hTRep) (qU z).
rewrite /slice_time_transverse_coefficient
  (real_seminorm_scale (hWN p).1) normrX normrN normr1 expr1n mul1r.
have hSharp := @slice_time_transverse_contraction_mass R h2 N j p
  (Dh (set_val z)) (phi (h (set_val z))) (exterior_reindex e (xiT (qU z))).
apply: (le_trans hSharp).
rewrite current_vector_mass_reindex.
have hW := @slice_time_coarse_weight_nonnegative R h2 N j U h phi (set_val z).
by move: (ler_wpM2l hW hUnit); rewrite mulr1.
Qed.

(** Source for [slice_time_variation_product_integrals]: the
    two nonnegative weights in Federer 4.3.9 (2), p. 445,
    have finite integrals against the original product
    variation, multiplied by any bounded continuous scalar
    function of the spatial coordinate. The constant
    function one is used for the mass in (3), p. 446. *)
Lemma slice_time_variation_product_integrals (gamma : UT -> R) :
  continuous (gamma : UT -> real_line_metric R) ->
  (exists G : R, 0 <= G /\ forall x, `|gamma x| <= G) ->
  is_measure_summable mu (real_total_integrand (fun z => w1 z * gamma (qU z))) /\
  is_measure_summable mu (real_total_integrand (fun z => w2 z * gamma (qU z))).
Proof.
move=> hGamma [G [hG hg]].
have hId := (@measurable_identity_iff_open_sets R CT mu hm).2 (radon_open_measurable hr).
have hQcont : continuous (fun z : CT => qU z).
  move=> z; exact: (continuous_comp (@current_cartesian_domain_split_continuous R 1 N A U z)
    (@second_projection_continuous _ _ (splitz z))).
have hGcont : continuous (fun z : CT => (gamma (qU z) : real_line_metric R)).
  move=> z; exact: continuous_comp (hQcont z) (hGamma (qU z)).
have hMeasG := measurable_total_borel_postcomposition hm hId (continuous_borel_function hGcont).
have hMeas1 := @slice_time_transverse_mass_measurable R h2 N j p m e U hU h hh T hTRep hPRep phi hPhi.
have hMeas2 := @slice_time_coarse_weight_measurable R h2 N j U h hh mu hm hr phi hPhi.
have hM1 := measurable_partial_real_embedding hm (measurable_total_real_multiply hm hMeas1 hMeasG).
have hM2 := measurable_partial_real_embedding hm (measurable_total_real_multiply hm hMeas2 hMeasG).
have [d [_ hd]] := @current_finite_mass_value R h2 N.+1 (p+n) V hV P hPFin.
have hTotal : mu setT = d%:E.
  by rewrite -(@current_represented_mass_total R h2 N.+1 (p+n) V hV P hPRep).
have [K hK] := hPF.
have hSpt := @current_radon_outside_support_null R h2 N.+1 (p+n) V hV P hPRep.
have hKae : measure_almost_everywhere mu
    [set z : CT | smooth_compact_carrier K (set_val z)].
  apply: (measure_almost_everywhere_mono hm _ hSpt)=> z hz.
  exact: (@flat_current_supported_support R h2 N.+1 (p+n) V hV K P hK (set_val z) hz).
have [B [hB hW]] := @slice_time_coarse_weight_compact_bound R h2 N j U h hh
  (smooth_compact_carrier K) (smooth_compact_is_compact K) (smooth_compact_in_domain K) phi hPhi.
have hB1 : measure_almost_everywhere mu [set z | `|w1 z * gamma (qU z)| <= B*G].
  apply: (measure_almost_everywhere_mono hm _ hKae)=> z hz.
  change (`|w1 z * gamma (qU z)| <= B * G).
  rewrite normrM (ger0_norm (real_seminorm_nonnegative (hWN p).1 _)).
  exact: ler_pM (real_seminorm_nonnegative (hWN p).1 _)
    (normr_ge0 _) (le_trans (slice_time_weight_order z) (hW (set_val z) hz)) (hg (qU z)).
have hB2 : measure_almost_everywhere mu [set z | `|w2 z * gamma (qU z)| <= B*G].
  apply: (measure_almost_everywhere_mono hm _ hKae)=> z hz.
  change (`|w2 z * gamma (qU z)| <= B * G).
  have hw2 := @slice_time_coarse_weight_nonnegative R h2 N j U h phi (set_val z).
  rewrite normrM (ger0_norm hw2).
  exact: ler_pM hw2 (normr_ge0 _) (hW (set_val z) hz) (hg (qU z)).
split.
- exact: (@slice_time_finite_ae_integral R CT mu hm d (B * G)
    (fun z : CT => w1 z * gamma (qU z)) hTotal hM1 hB1).
- exact: (@slice_time_finite_ae_integral R CT mu hm d (B * G)
    (fun z : CT => w2 z * gamma (qU z)) hTotal hM2 hB2).
Qed.

(** Source for [slice_time_variation_product_action]: the
    ordered wedge action in the proof of Federer 4.3.9 (2),
    p. 446, after the time-space projection. *)
Lemma slice_time_variation_product_action (psi : @current_test_space R h2 N U hU p) :
  is_measure_integral mu (real_total_integrand (fun z : CT =>
    pairing (coefficient z) (@current_test_value R h2 N U hU p psi (set_val (qU z)))))
    (@current_value R h2 N U hU p Q psi)%:E.
Proof.
have hInt := @slice_time_transverse_test_action R h2 N j p m e U hU h hL hh
  T hTRep hPF hPRep hPFin phi hPhi slice_time_contraction_supported_flat psi.
have hCoord z : set_val (qU z) = q (set_val z).
  exact: (congr1 snd (@current_cartesian_domain_split_values R 1 N A U z)).
by rewrite (funext (fun z : CT => congr1 (fun x =>
  pairing (coefficient z) (@current_test_value R h2 N U hU p psi x)) (esym (hCoord z)))) in hInt.
Qed.

(** Source for [federer_4_3_9_2]: both variation inequalities of
    Federer 4.3.9 (2), p. 445. The first is the supremum over
    spatial tests from 4.1.5, p. 350. The second is comparison
    of the two weights calculated on p. 446. The two right
    sides are the actual iterated integrals with time on [0,1]. *)
Theorem federer_4_3_9_2 (gamma : UT -> R) (hGamma : KL gamma) :
  exists (hQ : repX p Q) (b a c : R),
    is_measure_integral (var hQ) (real_total_integrand gamma) b%:E /\
    TimeIntegral (fun z : CT => w1 z * gamma (qU z)) a /\
    TimeIntegral (fun z : CT => w2 z * gamma (qU z)) c /\
    b <= a /\ a <= c.
Proof.
have hFirst g : KL g -> is_measure_summable mu (real_total_integrand (fun z => w1 z * g (qU z))).
  move=> hg.
  exact: (slice_time_variation_product_integrals hg.1.1 (compact_support_uniform_bound hg.1)).1.
have hPoint : measure_almost_everywhere mu [set z | WN p (coefficient z) <= w1 z].
  apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm))=> z _.
  exact: lexx.
have [hQ hQBound] := @slice_time_projected_variation_bound R h2 N p U hU CT mu hm
  (fun z => qU z) (fun z => coefficient z) (fun z => w1 z) Q
  slice_time_variation_product_action hPoint hFirst.
have [a ha] := hFirst gamma hGamma.
have [c hc] := (slice_time_variation_product_integrals hGamma.1.1
  (compact_support_uniform_bound hGamma.1)).2.
have hMu := (@slice_time_normalised_transport R h2 N.+1 V hV m.+1 (p+n) eP
  P0 hP0Rep hPRep).1.
have ha0 := ha; rewrite hMu in ha0.
have hc0 := hc; rewrite hMu in hc0.
have hQBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N p U hU Q hQ).
have [b hb] := @radon_positive_compact_summability R UT (var hQ)
  (distribution_representation_measure hQBase) (distribution_representation_radon hQBase) gamma hGamma.
exists hQ,b,a,c; split; first exact: hb.
split.
- exact: (@slice_time_product_fubini R h2 N m U hU T hTRep hP0Rep _ _ ha0).
split.
- exact: (@slice_time_product_fubini R h2 N m U hU T hTRep hP0Rep _ _ hc0).
split; first exact: hQBound hQ gamma a b hGamma ha hb.
rewrite -lee_fin.
apply: (measure_integral_monotone hm ha hc).
apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm))=> z _.
exists (w1 z*gamma (qU z))%:E,(w2 z*gamma (qU z))%:E.
rewrite !real_total_integrand_graph; split=> //; split=> //.
have hGammaPos : 0 <= gamma (qU z) := hGamma.2 (qU z).
rewrite lee_fin.
exact (ler_wpM2r hGammaPos (slice_time_weight_order z)).
Qed.

(** Source for [slice_time_smooth_projected_mass_majorant]: the
    application of the pointwise calculation of Federer 4.3.9 (2),
    p. 446, to the unit-norm tests of the mass in (3), p. 446. *)
Lemma slice_time_smooth_projected_mass_majorant (w : CT -> R) (a : R) :
  measure_almost_everywhere mu [set z | w2 z <= w z] ->
  is_measure_integral mu (real_total_integrand w) a%:E ->
  (MX p Q <= a%:E)%E.
Proof.
move=> hW ha.
have hSize : measure_almost_everywhere mu [set z | WN p (coefficient z) <= w z].
  apply: (measure_almost_everywhere_mono hm _ hW)=> z hz.
  exact: le_trans (slice_time_weight_order z) hz.
exact: (@slice_time_projected_mass_bound R h2 N p U hU CT mu hm
  (fun z => qU z) (fun z => coefficient z) w Q slice_time_variation_product_action hSize a ha).
Qed.
End SliceTimeVariation.
