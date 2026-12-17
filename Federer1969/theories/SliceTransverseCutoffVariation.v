(** Federer (1969), 4.3.11, p. 449: a compact smooth chart
    cutoff preserves a finite Hausdorff upper bound for
    the variation. Use the actual smooth contraction of
    4.1.7, pp. 355–356, and the density law on p. 358. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  ExteriorGrading AlternatingForms CurrentSpaces CurrentDomain CurrentCoefficientNorms
  CurrentCoefficientCompleteness CurrentIntegrationCriterion CurrentMassTestBound
  CurrentContraction CurrentSupportGeometry CurrentMeasurableProducts CurrentMeasurableProductCoefficients
  CurrentMeasurableMultiplierRepresentation CurrentMeasurableSmoothAgreement CurrentRepresentedDensityVariation
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP OpenCurrentDensityUP
  SmoothTestSpaces NormBoundedBilinearUP MeasureUP MeasureBasic MeasureDensity MeasurePushforward
  BorelRegularMeasureUP RadonBorelRegularity NonnegativeDensitySetUpperBound RealFiniteDensityIntegral
  SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CutoffVariation.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N m : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set XT.
Hypothesis hU : forall x,U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R N U).
Local Notation C := (@current_space R h2 N U hU m).
Local Notation Rep := (@is_integration_representable_current R h2 N m U hU).
Local Notation G T hT := (@CurrentOpenAmbientVariation.value R h2 N m U hU T hT).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 N m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 N m).
Local Notation A0 := (A_m X R^o 0%N).
Local Notation AN := (@current_form_comass R h2 N 0%N).
Local Notation hAN := (@current_form_comass_real_norm R h2 N 0%N).
Local Notation hE := (@current_smooth_space_laws R h2 N U hU 0%N).
Local Notation product := (@current_density_form_contraction R h2 N 0%N m).
Variables (T : C) (hT : Rep T).
Variable (w : @current_test_space R h2 N U hU 0%N).
Local Notation phi := (smooth_test_inclusion hE w).
Local Notation S := (@current_contraction R h2 N 0 m U hU phi T).
Local Notation mu := (@NormalisedCurrent.measure R h2 N m U hU T hT).
Local Notation eta := (@NormalisedCurrent.auxiliary_density R h2 N m U hU T hT).
Local Notation wt x := (@current_test_value R h2 N U hU 0%N w (set_val x)).
Local Notation value x := (product (eta x) (wt x)).
Local Notation base := (normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2 N m U hU T hT)).
Local Notation hm := (distribution_representation_measure base).
Local Notation hr := (distribution_representation_radon base).

(** Source for [slice_transverse_cutoff_variation]: a normal
    cutoff before forming the coordinate image in Federer
    4.3.11, p. 449, has variation bounded by the original
    variation times a real constant. *)
Theorem slice_transverse_cutoff_variation :
  exists (hS : Rep S) (c : R), 0<c /\
    forall A : set XT, (G S hS A<=c%:E*G T hT A)%E.
Proof.
pose hField := @current_smooth_form_variation_summable R h2 N 0%N m U hU T hT phi.
have hRep := @current_measurable_multiplier_representation R h2 N m m U hU A0 AN hAN
  (@current_form_separable R h2 N 0%N) product
  (@current_density_form_contraction_bounded R h2 N 0%N m) T hT (fun x : UT=>wt x) hField.
change (@is_current_integration_representation R h2 N m U hU
  (@current_measurable_contraction R h2 N 0%N m U hU T hT (fun x : UT=>wt x) hField)
  mu (fun x : UT=>value x)) in hRep.
rewrite current_measurable_contraction_smooth_agreement in hRep.
pose hS : Rep S := ex_intro _ mu (ex_intro _ (fun x : UT=>value x) hRep).
have hLocal : @is_locally_integrable_open_current_density R h2 N m U mu (fun x : UT=>value x) :=
  conj (distribution_representation_weak_measurable hRep) (distribution_representation_compact_norm hRep).
have eV := @current_represented_original_variation R h2 N m U hU mu hm hr
  (fun x : UT=>value x) hLocal S hRep hS.
have [c0 [hc0 hB]] := @current_test_positive_comass_bound R h2 N 0%N U hU w.
have [d [hd hBD]] := (@current_density_form_contraction_bounded R h2 N 0%N m).2.
have hDb x : VN (value x)<=d*c0.
  have hE := normalised_distribution_density_unit_bound (@NormalisedCurrent.laws R h2 N m U hU T hT) x.
  have h := hBD (eta x) (wt x).
  apply: le_trans h _.
  apply: (ler_wpM2l hd).
  have hC := ler_pM (real_seminorm_nonnegative hVN.1 _)
    (real_seminorm_nonnegative hAN.1 _) hE (@hB (set_val x) (set_valP x)).
  by rewrite mul1r in hC.
pose c := d*c0+1.
have hc : 0<c := ltr_wpDl (mulr_ge0 hd (ltW hc0)) ltr01.
exists hS,c; split=> // A.
rewrite !current_open_ambient_variation_actual /measure_pushforward eV.
have hD := real_finite_density_total_laws (measure_with_density_laws mu
  (real_total_integrand (fun x : UT=>VN (value x)))).
apply: (@nonnegative_density_set_upper_bound R UT mu _ hm (fun x=>(VN (value x))%:E)
  (set_val @^-1` A) c (borel_regular_is_regular hm (radon_borel_regular hm hr)) hD hc).
move=> x _; rewrite lee_fin.
have h1 : d*c0<=c by rewrite /c lerDl.
exact: (le_trans (hDb x) h1).
Qed.
End CutoffVariation.
