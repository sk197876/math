(** Federer (1969), 4.5.8, pp. 481-482: the bound for the masses of
    (S restricted DY_1 ^ ... ^ DY_n ^ Y_{n+1}) restricted g_r, where
    g_r = b_(r+1)(Y_{n+1}) (f_phi o p)^2 (NormalTopDensityTests.v):
      M(Q restricted g_r) = ||Q||(|g_r|)
        <= B^2 ||Q||(p^{-1}(spt phi)) < oo,
    B = sup |f_phi|, uniformly in r, because p_# ||Q|| is a Radon
    measure.  Supplied proof detail of "T = E^n restricted gamma"
    (step P6'-b of PROGRESS.md). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  AlternatingForms AlternatingZero CurrentCoefficientNorms
  CurrentZeroCovectorMaps CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed NormalCurrentsUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralBounds MeasureIntegralUniqueness MeasureSubsetIntegral
  MeasureUpperIntegralMonotone PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension PartialZeroExtensionLaws PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic SlicePropertiesFlatSummable
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureExtendedCharacteristicIntegral ExtendedRealOrderTopology
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP DistributionSubspaceTestValues
  DistributionVariationDomain CompactSupportFunctionUP RadonMeasureUP
  SmoothTestSpaces SmoothTestEvaluation CurrentTestFormProduct
  CurrentContraction CurrentMassSealed SlicePropertiesIntegral
  NormalTopCutoff NormalTopSlab NormalTopSlabForm NormalTopCoefficient
  NormalTopForms
  NormalTopStatement NormalTopIntegrable NormalTopDensityTests
  NormalTopDensityMass NormalTopDensityUpper.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopDensityWeight.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation ZT := (real_norm_metric_space hNZ).
Local Notation VT := (set_type (setT : set ZT)).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation DTZ m := (@current_test_space R h2 n setT hV m).
Local Notation hE m := (@current_smooth_space_laws R h2 (n + 1) setT hU m).
Local Notation inc m := (smooth_test_inclusion (hE m)).
Local Notation contract0 m beta T :=
  (@current_contraction R h2 (n + 1) 0 m setT hU (inc 0 beta) T).
Local Notation var m P hP :=
  (@NormalisedCurrent.measure R h2 (n + 1) m setT hU P hP).
Local Notation lnormal S :=
  (@is_locally_normal_current R h2 (n + 1) setT hU n S).
Local Notation p := (@normal_top_projection R n).
Local Notation M0 := (@CurrentMass.value R h2 (n + 1) 0 setT hU).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation NAZ := (@current_form_comass R h2 n n).
Local Notation hNAZ := (@current_form_comass_real_norm R h2 n n).
Local Notation EZ := (@current_smooth_space R h2 n setT hV n).
Local Notation evZ := (@current_smooth_value R h2 n setT hV n).
Local Notation hEZ := (@current_smooth_space_laws R h2 n setT hV n).
Local Notation dvaluesZ := (@distribution_domain_values R ZT setT
  (A_m Z R^o n) (DTZ n) (smooth_test_values_hom hEZ)).
Local Notation cyl := (@normal_top_cylinder R n).
Local Notation gw phi r := (@normal_top_density_weight R h2 d phi r).
Local Notation Q S := (normal_top_lower_current S).

Variables (S : C n) (hS : lnormal S).
Hypothesis hRad : @normal_top_radon_hypotheses R h2 n S.

(** Source for [normal_top_density_weight_bound]: M(Q restricted g_r)
    = ||Q||(|g_r|) <= B^2 ||Q||(p^{-1}(spt phi)) < oo for all r, where
    Q = S restricted DY_1 ^ ... ^ DY_n ^ Y_{n+1}, |f_phi| <= B, and
    p_# ||Q|| is a Radon measure by hypothesis, Federer 4.5.8, p. 481
    (4.1.7, p. 356, and 2.4.3, p. 81).  Supplied proof detail. *)
Lemma normal_top_density_weight_bound (phi : DTZ n) :
  exists K0 : R, forall r, (M0 (contract0 0 (gw phi r) (Q S)) <= K0%:E)%E.
Proof.
have hQ := normal_top_lower_represented hS.1.
have hRQ : is_radon_measure (normal_top_image (normal_top_variation (Q S))).
  by case: hRad.
pose K := real_function_support (fun v : VT => NAZ (dvaluesZ phi v)).
have hK : compact K := (@smooth_test_original_continuous_field R Z
  (A_m Z R^o n) NZ NAZ hNZ hNAZ setT EZ evZ hEZ phi).2.
have [_ hfin] := @normal_top_cylinder_finite R h2 n (Q S) hRQ K hK.
rewrite (normal_top_variation_represented hQ) in hfin.
have hCm := @normal_top_cylinder_measurable R h2 n (Q S) hQ hRQ K hK.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 (n + 1) 0 setT hU (Q S) hQ)).
have [_ [B [hB0 hB]]] := @normal_top_density_coefficient_baire R h2 d phi.
pose s := @CharacteristicFunction.value R UT (cyl K).
have hs := @CharacteristicFunction.laws R UT (cyl K).
have hfn : var 0 (Q S) hQ (cyl K) \is a fin_num.
  by rewrite ge0_fin_numE ?(measure_nonnegative hm).
have hG : is_measure_integral (var 0 (Q S) hQ)
    (real_total_integrand (fun x => B ^+ 2 * s x))
    (B ^+ 2 * fine (var 0 (Q S) hQ (cyl K)))%:E.
  apply: real_total_integral_scale; first exact: hm.
  rewrite slice_real_total_integrandE fineK //.
  have hch := measure_total_characteristic_integral hm hs hCm.
  exact hch.
exists (B ^+ 2 * fine (var 0 (Q S) hQ (cyl K))) => r.
rewrite (normal_top_contraction_mass hQ) /measure_subset_upper_integral.
rewrite -(measure_upper_integral_unique
  (measure_upper_integral_specification _ _) hG.2.1).
apply: (measure_upper_integral_monotone hm).
apply: (measure_almost_everywhere_mono hm _
  (measure_almost_everywhere_true hm)) => x _.
have [_ h1] := normal_top_density_test_values phi r x.
have hv : zero_form_value (@current_test_value R h2 (n + 1) setT hU 0
    (gw phi r) (set_val x)) = normal_top_slab_cutoff r.+1 (set_val x) *
    (coef phi (p (set_val x)) * coef phi (p (set_val x))).
  by rewrite -[RHS](@current_scalar_zero_form_inverse R (n + 1)) -h1.
exists (`|normal_top_slab_cutoff r.+1 (set_val x) *
    (coef phi (p (set_val x)) * coef phi (p (set_val x)))|)%:E.
exists (B ^+ 2 * s x)%:E; split.
  apply/partial_zero_extension_whole_graph/real_total_integrand_graph.
  by rewrite hv.
split; first exact/real_total_integrand_graph.
rewrite lee_fin.
have /andP[hb0 hb1] := normal_top_cutoff_range r.+1
  (@normal_top_height R n (set_val x)).
case: (pselect (cyl K x)) => hx.
  rewrite /s (characteristic_on_set hs hx) mulr1 !normrM (ger0_norm hb0).
  rewrite -[B ^+ 2]mul1r expr2; apply: ler_pM => //.
    by rewrite mulr_ge0.
  by apply: ler_pM => //; exact: hB.
have hz : coef phi (p (set_val x)) = 0.
  apply: normal_top_coefficient_support => hKx; apply: hx.
  by exists (@normal_top_point R n (p (set_val x))).
by rewrite hz !mulr0 normr0 /s (characteristic_off_set hs hx) mulr0.
Qed.

End NormalTopDensityWeight.
