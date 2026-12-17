(** Federer (1969), 4.3.9 (3), p. 446: the Daniell integral
    in the printed estimate is the image of the variation
    of the time product weighted by the displacement and
    the constant spatial Lipschitz power. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormRegularity
  NormOpenDomainLaws NormClassZeroTopology InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate EuclideanBlockLinearMaps
  EuclideanBlockCoordinates CurrentDomain CurrentSpaces CurrentCartesianDomain
  CurrentCartesianDomainMapsSealed CurrentCartesianDomainMapsLaws CurrentHomotopyUP
  CurrentHomotopyDomain CurrentCompactTimeCylinder CurrentFlatTimeCylinder
  CurrentIntegrationCriterion CurrentMassSealed CurrentMassBasic CurrentMassRepresentation CurrentFiniteMassRepresentation
  NormalisedCurrentSealed CurrentRadonSupport LipschitzUP OpenLocalLipschitzCompact
  FlatCurrentsUP FlatCurrentFinite SmoothCompactSet DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP CurrentAffineHomotopySealed CurrentAffineHomotopyLocalLipschitz
  CurrentAffineWeightContinuity CurrentContinuousPushforwardWeight ContinuousRadonDensity
  CompactCarriedContinuousIntegral CompactSupportedPushforwardRegularity
  IsotropyGroupTopology MetricSubsetBackground TopologicalProductMaps ContinuousBorelPreimages
  MeasureUP MeasureBasic MeasureSplit RadonMeasureUP RadonBorelRegularity
  MeasureAlmostUP MeasureAlmostBasic MeasureDensity MeasureDensityNullSets MeasurePushforward
  MeasureDerivationContext BorelRegularMeasureUP TopologicalBorel
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness MeasureSubsetIntegral
  DensityCharacteristicIntegral PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension PartialExtendedOrderLoci SummableRealFunctionUP
  MeasureIntegralComparison LebesgueScalarMeasure RealMetricBackground
  SliceTimeProducts SliceTimeProductMeasures.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceTimeAffineMeasure.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N n m j : nat.
Local Notation X := (R_n R N).
Local Notation Z := (R_n R N.+1).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R N.+1)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R N.+1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation ZT := (real_norm_metric_space hNZ).
Local Notation A := (@current_homotopy_time_domain R setT).
Local Notation hA := (@current_homotopy_time_domain_open R setT (slice_time_full_interval R)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation V := (@current_homotopy_product_domain R N setT U).
Local Notation hV := (@current_cartesian_domain_open R 1 N A U hA hU).
Local Notation CT := (current_domain R N.+1 V).
Local Notation CTM := (@metric_subset R ZT V).
Local Notation UT := (current_domain R N U).
Local Notation q := (@euclidean_last_block_map R 1 N).
Local Notation splitz := (@CartesianCurrentDomain.split R 1 N A U).
Local Notation qU z := (splitz z).2.
Local Notation CZ d := (@current_space R h2 N.+1 V hV d).
Local Notation CX d := (@current_space R h2 N U hU d).
Local Notation MZ d := (@CurrentMass.value R h2 N.+1 d V hV).
Local Notation MX d := (@CurrentMass.value R h2 N d U hU).
Variable K : smooth_compact_set hNX U.
Variable T : CX m.
Hypothesis hTF : @is_flat_current_supported_in R h2 N m U hU K T.
Hypothesis hTFin : (MX m T < +oo)%E.
Local Notation P := (slice_time_product T).
Let hTRep := @current_finite_mass_representation R h2 N m U hU T hTFin.
Let hPFin := @slice_time_product_finite_mass R h2 N m U hU T hTFin.
Let hPRep := @current_finite_mass_representation R h2 N.+1 m.+1 V hV P hPFin.
Local Notation mu := (@NormalisedCurrent.measure R h2 N.+1 m.+1 V hV P hPRep).
Let hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N.+1 m.+1 V hV P hPRep).
Let hm := distribution_representation_measure hBase.
Let hr := distribution_representation_radon hBase.
Local Notation KC := (@current_compact_time_cylinder R N setT U (slice_time_full_interval R) K).
Local Notation K0 := [set z : CTM | smooth_compact_carrier KC (set_val z)].
Variables f g : X -> Y.
Hypotheses (hF : @is_locally_metric_lipschitz R XT YT U f)
  (hG : @is_locally_metric_lipschitz R XT YT U g).
Variable L : R.
Hypothesis hL0 : 0 <= L.
Local Notation h := (@CurrentAffineHomotopy.value R N n f g).
Local Notation hC z := (h (set_val z)).
Local Notation w z := (NY (g (q (set_val z))-f (q (set_val z))) * L^+j).
Local Notation W := (real_total_integrand (fun z : CT => w z)).
Local Notation lambda := (measure_with_density mu W).

(** Source for [slice_time_affine_measure]: the controlling
    measure in Federer 4.3.9 (3), p. 446, whose Daniell
    value on a target test is the integral of the test
    pulled back along the original affine homotopy. *)
Definition slice_time_affine_measure : set YT -> \bar R :=
  measure_pushforward (fun z : CT => (hC z : YT)) lambda.
Local Notation Mu := slice_time_affine_measure.

Local Lemma slice_time_affine_control_weight_continuous :
  continuous (fun z : CT => (w z : R^o)).
Proof.
have hq : continuous (fun z : CT => qU z).
  move=> z; exact: (continuous_comp (@current_cartesian_domain_split_continuous R 1 N A U z)
    (@second_projection_continuous _ _ (splitz z))).
have hQValue (z : CT) : set_val (qU z) = q (set_val z).
  exact: (congr1 snd (@current_cartesian_domain_split_values R 1 N A U z)).
have hf0 := @norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY U f hU hF.
have hg0 := @norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY U g hU hG.
have hf := @norm_class_zero_restriction_continuous R X Y NX NY hNX hNY U f hf0.
have hg := @norm_class_zero_restriction_continuous R X Y NX NY hNX hNY U g hg0.
have hfz : continuous (fun z : CT => (f (q (set_val z)) : YT)).
  move=>z.
  have hAgree : (fun y : CT => (f (q (set_val y)) : YT)) =
      (fun y : CT => (f (set_val (qU y)) : YT)).
    by apply: funext=> y; rewrite hQValue.
  rewrite hAgree; exact: continuous_comp (hq z) (hf (qU z)).
have hgz : continuous (fun z : CT => (g (q (set_val z)) : YT)).
  move=>z.
  have hAgree : (fun y : CT => (g (q (set_val y)) : YT)) =
      (fun y : CT => (g (set_val (qU y)) : YT)).
    by apply: funext=> y; rewrite hQValue.
  rewrite hAgree; exact: continuous_comp (hq z) (hg (qU z)).
have hLconst : continuous (fun _ : CT => (L : R^o)) by exact: cst_continuous.
have hResult := @current_affine_weight_continuous R CT Y NY hNY
  (fun z => f (q (set_val z))) (fun z => g (q (set_val z)))
  (fun _ => (L : R^o)) j hfz hgz hLconst.
exact hResult.
Qed.
Local Lemma slice_time_affine_control_weight_nonnegative (z : CT) : 0 <= w z.
Proof.
exact: mulr_ge0 (inner_norm_nonnegative (@euclidean_inner_productP R n) _)
  (exprn_ge0 j hL0).
Qed.

(** Source for [slice_time_affine_control_carried]: the
    time product of Federer 4.3.9 (3), p. 446, is carried on
    [0,1] times K by the support and flat product estimates
    of 4.1.8, p. 360, and 4.1.12, p. 369. *)
Local Lemma slice_time_affine_control_carried : mu (~` K0) = 0%E.
Proof.
have hFlat := @flat_current_time_cylinder R h2 N m setT U
  (slice_time_full_interval R) hU K T hTF.
have hSpt := @current_radon_outside_support_null R h2 N.+1 m.+1 V hV P hPRep.
have hAlmost : measure_almost_everywhere mu K0.
  apply: (measure_almost_everywhere_mono hm _ hSpt)=> z hz.
  exact: (@flat_current_supported_support R h2 N.+1 m.+1 V hV KC P hFlat (set_val z) hz).
exact: hAlmost.
Qed.

Local Lemma slice_time_affine_control_compact : compact K0.
Proof.
exact: (@set_type_compact_preimage ZT V (smooth_compact_carrier KC)
  (smooth_compact_is_compact KC) (smooth_compact_in_domain KC)).
Qed.
Local Lemma slice_time_affine_control_map_continuous : continuous (fun z : CT => (hC z : YT)).
Proof.
have hh := @current_affine_homotopy_locally_lipschitz R N n f g setT
  (slice_time_full_interval R) U hU hF hG.
have hh0 := @norm_open_local_lipschitz_class_zero R Z Y NZ NY hNZ hNY V h hV hh.
exact: (@norm_class_zero_restriction_continuous R Z Y NZ NY hNZ hNY V h hh0).
Qed.
Local Notation hW := slice_time_affine_control_weight_continuous.
Local Notation hW0 := slice_time_affine_control_weight_nonnegative.
Local Notation hWL := (@measure_with_density_laws R CT mu W).
Local Notation hMeasW := (@continuous_radon_density_measurable R CTM mu hm hr (fun z => w z) hW).
Local Notation hPosW := (@continuous_radon_density_nonnegative R CTM mu hm (fun z => w z) hW0).
Local Notation hl := (@measure_with_density_is_measure R CT mu hm W hPosW).

Local Lemma slice_time_affine_source_weight_finite : (lambda setT < +oo)%E.
Proof.
have [b [_ hb]] := @current_finite_mass_value R h2 N.+1 m.+1 V hV P hPFin.
have hTotal : mu setT = b%:E.
  by rewrite -(@current_represented_mass_total R h2 N.+1 m.+1 V hV P hPRep).
have [c hc] := @compact_carried_continuous_integral_exists R CTM mu hm hr
  b hTotal K0 slice_time_affine_control_compact slice_time_affine_control_carried
  (fun z => w z) hW.
have hi := @measurable_density_subset_integral R CT mu lambda hm W setT
  hWL hPosW hMeasW (measure_measurable_whole hm).
have hc' : is_measure_subset_integral mu setT W c%:E.
  apply: (@measure_integral_graph_equivalent R CT mu _ _ _ _ hc)=> z a.
  by symmetry; apply: partial_function_zero_extension_on; exact: Logic.I.
by rewrite (measure_integral_unique hi hc') ltry.
Qed.

(** Source for [slice_time_affine_measure_finite]: the
    original measure in Federer 4.3.9 (3), p. 446, has finite
    mass on the compact image of the time cylinder. *)
Lemma slice_time_affine_measure_finite : (Mu setT < +oo)%E.
Proof. exact: slice_time_affine_source_weight_finite. Qed.

(** Source for [slice_time_affine_measure_derivation]: the
    measure used in Federer 4.3.9 (3), p. 446, belongs to
    the class of 2.9.1, p. 152, needed for 2.9.7, pp. 155–156. *)
Lemma slice_time_affine_measure_derivation : is_derivation_measure Mu.
Proof.
have hRadon := @current_continuous_source_weight_radon R h2 N.+1 m.+1 V hV P hPRep
  (fun z => w z) hW hW0.
have hCarried := @measure_density_null_set R CT mu lambda hm W (~` K0) hWL
  slice_time_affine_control_carried.
have hMu := @measure_pushforward_is_measure R CT YT (fun z => hC z) lambda hl.
constructor; first exact: hMu.
- exact: (@compact_supported_continuous_pushforward_borel_regular R CTM YT lambda hl
    (radon_borel_regular hl hRadon) K0 (fun z => hC z) (@metric_hausdorff R YT)
    slice_time_affine_control_compact slice_time_affine_control_map_continuous
    slice_time_affine_source_weight_finite hCarried).
- move=> B _; exact: le_lt_trans (measure_mono hMu (subsetT B))
    slice_time_affine_measure_finite.
Qed.

(** Source for [slice_time_affine_measure_characteristic]: the
    right-hand integrand in Federer 4.3.9 (3), pp. 445–446.
    The weighted image on a Borel set is evaluated by the
    density identity of 2.4.10, p. 85. *)
Lemma slice_time_affine_measure_characteristic (B : set YT) (hB : borel_set B) :
  is_measure_integral mu (real_total_integrand (fun z : CT =>
    if pselect (B (hC z)) then w z else 0)) (Mu B).
Proof.
have hPre := @continuous_borel_preimage CT YT (fun z => hC z)
  slice_time_affine_control_map_continuous B hB.
have hMB := borel_regular_borel_measurable hm (radon_borel_regular hm hr) hPre.
have hi := @measurable_density_subset_integral R CT mu lambda hm W
  ((fun z => hC z) @^-1` B) hWL hPosW hMeasW hMB.
apply: (@measure_integral_graph_equivalent R CT mu _ _ _ _ hi)=> z a.
rewrite real_total_integrand_graph.
case: pselect=> hz; first by rewrite partial_function_zero_extension_on // real_total_integrand_graph.
by rewrite partial_function_zero_extension_off //; split=> ->.
Qed.

(** Source for [slice_time_affine_measure_fubini]: the
    characteristic weighted image in Federer 4.3.9 (3),
    pp. 445–446, is the iterated time and variation integral.
    The source is the actual product variation of 4.1.8,
    p. 361, and the change to iterated integrals is 2.6.2(4),
    pp. 115 and 117. *)
Lemma slice_time_affine_measure_fubini (B : set YT) (hB : borel_set B) :
  is_measure_subset_integral (@lebesgue_scalar_measure R) (`[0,1] : set (real_line_metric R))
    (@slice_time_iterated_scalar_integrand R h2 N m U hU T hTRep
      (real_total_integrand (fun z : CT => if pselect (B (hC z)) then w z else 0))) (Mu B).
Proof.
exact: (@slice_time_product_fubini R h2 N m U hU T hTRep hPRep _ _
  (slice_time_affine_measure_characteristic hB)).
Qed.
End SliceTimeAffineMeasure.
