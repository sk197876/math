(** Federer (1969), 4.5.8, p. 482, n = d + 1: the bound
    |<S,p,y>(b_(r+1) Y_{n+1})| <= ||<S,p,y>||(b_(r+1)(Y_{n+1}) |Y_{n+1}|)
    used for the domination in y (step L2b of PROGRESS.md).  Supplied
    proof detail. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  AlternatingForms CurrentCoefficientNorms CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed NormalCurrentsUP
  FlatCurrentsUP MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureUpperIntegralMonotone MeasureUpperIntegralNonnegative
  MeasureUpperIntegralPositivePart MeasureIncreasingConvergence
  TotalExtendedLowerLimit PartialIncreasingLowerLimit
  PartialExtendedOrderLoci ExtendedRealOrderLimit StieltjesContinuityPoints
  SummableIncreasingLimits PartialFunctionUP PartialFunctionBasic
  SummableRealFunctionUP ExtendedRealOrderTopology
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP
  EuclideanLebesgueDimensions LipschitzUP SmoothTestSpaces
  SmoothTestEvaluation CurrentTestFormProduct CurrentContraction
  CurrentMassSealed MapSliceDefinition MapSliceSliceLaws MapSliceLocalFlat
  NormalTopCutoff NormalTopSlab NormalTopSlabForm NormalTopSliceBasic
  NormalTopCoefficient NormalTopForms NormalTopStatement
  NormalTopDensityTests NormalTopSliceNormal NormalTopDensityMass
  NormalTopDensityUpper NormalTopDensityFibre NormalTopDensityWeight
  NormalTopDensitySup NormalTopDensityInner NormalTopHeightIntegral
  NormalTopFunctional NormalTopIntegrable NormalTopSliceSupport
  VectorDaniellPairingMeasurability ContinuousRealIntegrandMeasurable
  RadonBorelRegularity RadonMeasureUP MeasureNonnegativeIntegral
  MeasureNonnegativeLowerIntegral MeasureIntegralAlmostEquality
  MeasureFiniteRealScaleIntegral SlicePropertiesIntegral MultivectorDualUP
  MultivectorDualSealed CurrentMultivectorDual CurrentZeroCovectorMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopDensityCutoffBound.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation DT m := (@current_test_space R h2 (n + 1) setT hU m).
Local Notation DTZ m := (@current_test_space R h2 n setT hV m).
Local Notation hE m := (@current_smooth_space_laws R h2 (n + 1) setT hU m).
Local Notation inc m := (smooth_test_inclusion (hE m)).
Local Notation contract0 m beta T :=
  (@current_contraction R h2 (n + 1) 0 m setT hU (inc 0 beta) T).
Local Notation rep m :=
  (@is_integration_representable_current R h2 (n + 1) m setT hU).
Local Notation var m P hP :=
  (@NormalisedCurrent.measure R h2 (n + 1) m setT hU P hP).
Local Notation lnormal S :=
  (@is_locally_normal_current R h2 (n + 1) setT hU n S).
Local Notation p := (@normal_top_projection R n).
Local Notation hp := (@normal_top_projection_lipschitz R n).
Local Notation slice T hT y :=
  (@map_slice R h2 (n + 1) n 0 setT hU p hp T hT y).
Local Notation M0 := (@CurrentMass.value R h2 (n + 1) 0 setT hU).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation Y := (@normal_top_height R n).
Local Notation ed m := (@MultivectorDual.evaluation R (R_n R (n + 1)) m).
Local Notation zf := (@current_scalar_zero_form R (n + 1)).
Local Notation beta phi r := (@normal_top_density_test R h2 d phi r).

Variables (S : C n) (hS : lnormal S).
Local Notation hL := (normal_top_locally_flat hS).
Local Notation Zy y := (normal_top_slice hL y).
Local Notation bY r := (fun x : UT =>
  normal_top_slab_cutoff r.+1 (set_val x) * Y (set_val x)).
Local Notation Uh j y hR := (measure_upper_integral (var 0 (Zy y) hR)
  (real_total_integrand (fun x : UT =>
    (normal_top_slab_cutoff j (set_val x) * `|Y (set_val x)|)%R))).

(** Source for [normal_top_slice_cutoff_bound]: under the hypotheses
    of [normal_top_slice_cutoff_integral],
    |<S,p,y>(b_(r+1) Y_{n+1})| <= ||<S,p,y>||(b_(r+1)(Y_{n+1}) |Y_{n+1}|)
    (Federer 2.4.11, p. 87; |<<S,p,y>->, c>| <= |c|), in the proof of
    4.5.8, p. 482.  Supplied proof detail. *)
Lemma normal_top_slice_cutoff_bound (chi : DTZ n) y (hR : rep 0 (Zy y)) r :
  var 0 (Zy y) hR [set x : UT | p (set_val x) <> y] = 0%E ->
  coef chi y = 1 ->
  (`|normal_top_extension (Zy y) (bY r)|%:E <= Uh r.+1 y hR)%E.
Proof.
move=> hN hc.
have hI := @normal_top_slice_cutoff_integral R h2 d S hS chi y hR r hN hc.
rewrite (normal_top_variation_represented hR) in hI.
have hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 (n + 1) 0 setT hU (Zy y) hR).
have hm := distribution_representation_measure hBase.
have hbr := radon_borel_regular hm (distribution_representation_radon hBase).
pose G (x : UT) := normal_top_slab_cutoff r.+1 (set_val x) * `|Y (set_val x)|.
have hGm := continuous_real_integrand_measurable hm hbr
  (@normal_top_height_cutoff_continuous R n r.+1).
have hnn : measure_almost_everywhere (var 0 (Zy y) hR)
    (partial_extended_nonnegative_locus (real_total_integrand G)).
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_true hm)) => x _.
  exists (G x)%:E; split; first exact/real_total_integrand_graph.
  have /andP[hb _] := normal_top_cutoff_range r.+1 (Y (set_val x)).
  by rewrite lee_fin mulr_ge0.
have [hGI hG0] := nonnegative_measurable_function_integral hm hGm hnn.
rewrite -/G (measure_upper_integral_unique
  (measure_upper_integral_specification _ _) hGI.2.1).
move: hGI hG0; case: (measure_lower_integral _ _) => [b|_ _|//].
- move=> hGI _.
  have hb x : `|ed 0 (normal_top_density (Zy y) x) (zf (bY r x))| <= G x.
    apply: le_trans (normal_top_zero_pairing_bound hR x _) _.
    rewrite normrM; have /andP[h0 _] :=
      normal_top_cutoff_range r.+1 (Y (set_val x)).
    by rewrite /normal_top_slab_cutoff ger0_norm.
  have [c [hcI hcb]] := real_total_dominated_integral hm hI.1 hGI hb.
  have hcI' := hcI; rewrite -(normal_top_variation_represented hR) in hcI'.
  by rewrite (normal_top_extension_value hcI') lee_fin.
- by rewrite leey.
Qed.

End NormalTopDensityCutoffBound.
