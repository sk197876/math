(** Federer (1969), 4.2.26, p. 430. The variation of a
    finite signed sum of distinct point currents is its
    absolute multiplicity against counting measure. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology finmap.
From Federer Require Import Hom Bilinear
  GrassmannAbbreviations EuclideanInnerProduct RealNormUP NormMetric
  InnerNorm InnerMetric NormDifferentialUP HilbertFormCompactness
  ExteriorGrading AlternatingPairing AlternatingZero
  CurrentSpaces CurrentPointEvaluation CurrentSupportGeometry
  CurrentCoefficientNorms CurrentDirac CurrentDiracDensity
  CurrentDiracRadonRepresentation CurrentZeroDegreeExteriorLaws
  CurrentVectorCompleteness CurrentRectifiableSourceUP
  CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed
  CurrentFiniteMassRepresentation SmoothCompactSet
  IntegralCurrentClassesUP RectifiableZeroPolyhedral RectifiableCurrentBasic
  RectifiableCurrentApproximationUP
  PolyhedralCurrentAlgebra PolyhedralCurrentFiniteSums
  IntegralPolyhedralZeroLipschitzImage
  AdmissibleDeformationRectifiableRestriction
  HausdorffMeasure HausdorffCountingMeasure CountingMeasure
  FiniteZeroHausdorffPointData FiniteHausdorffZeroRectifiability
  FiniteRealFibreSums MeasureUP MeasureAlmostBasic
  MeasureDensity MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureSubsetIntegral MeasureLpMembershipUP MeasureAlmostUP
  MeasurableFunctionUP PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension ExtendedRealOrderTopology SummableRealFunctionUP
  VectorDaniellRationalSpan SeparableVectorLone
  NuRepresentativeCarrierVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuRepresentativeZeroPoints.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation H := (@hausdorff_measure R IT 0%N).
Local Notation V := (exterior_power X 0%N).
Local Notation VN := (@current_vector_mass R h2 n 0%N).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n 0%N).
Local Notation unit := (@current_scalar_multivector_unit R n).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation CT := (@current_space R h2 n U hU 0%N).
Local Notation DT := (@current_test_space R h2 n U hU 0%N).
Local Notation ev := (@current_test_value R h2 n U hU 0%N).
Local Notation cv := (@current_value R h2 n U hU 0%N).
Local Notation delta := (@dirac_current R h2 n U hU).
Variable K : smooth_compact_set hNX U.
Variable F : {fset X}.
Hypothesis hFK : forall x, x \in F -> smooth_compact_carrier K x.
Local Notation B := [set x | x \in F].
Variable z : X -> int.

(** Source for [nu_zero_point_sum]: the degree-zero rectifiable
    currents in the decomposition of Federer 4.2.26, p. 430,
    as counted point masses. *)
Definition nu_zero_point_sum : CT :=
  \sum_(i : F) (z (val i))%:~R *: delta (val i).

(** Source for [nu_zero_point_density]: the signed degree-zero
    multiplicities in Federer 4.2.26, p. 430 as exterior scalars. *)
Definition nu_zero_point_density (x : X) : V :=
  if x \in F then (z x)%:~R *: unit else 0.

(** Source for [nu_zero_point_norm]: the original variation of a
    degree-zero coefficient has its absolute value, supporting
    Federer 4.2.26, p. 430. *)
Lemma nu_zero_point_norm x :
  VN (nu_zero_point_density x) =
    if x \in F then `|((z x)%:~R : R)| else 0.
Proof.
rewrite /nu_zero_point_density; case: ifP => _.
- rewrite (real_seminorm_scale hVN.1).
  by rewrite /unit /current_scalar_multivector_unit
    current_vector_mass_zeroth_scalar normr1 mulr1.
exact: real_seminorm_zero hVN.1.
Qed.

(** Source for [nu_zero_point_sum_rectifiable]: every modified
    finite point sum used in Federer 4.2.26, p. 430 is rectifiable
    in the original compact K. *)
Lemma nu_zero_point_sum_rectifiable :
  @is_rectifiable_current_supported_in R h2 n 0%N U hU K nu_zero_point_sum.
Proof.
apply: (@rectifiable_zero_polyhedral_iff R h2 n U hU K _).2.
rewrite /nu_zero_point_sum; elim/big_rec: _ => [|i T _ hT].
- exact: integral_polyhedral_current_zero.
apply: integral_polyhedral_current_add; last exact hT.
apply: integral_polyhedral_current_integer_multiple.
exact: (@integral_polyhedral_dirac_in_index R h2 n U hU K (val i)
  (@hFK (val i) (valP i))).
Qed.

(** Source for [nu_zero_point_integral]: the finite counting
    integrals of the point-current tests used in Federer
    4.2.26, p. 430. *)
Local Lemma nu_zero_point_integral (f : X -> R) :
  (forall x, ~ B x -> f x = 0) ->
  is_measure_integral H (real_total_integrand f)
    (\sum_(i : F) f (val i))%:E.
Proof.
move=> hOff.
have hH := @hausdorff_measure_is_measure R IT 0%N.
have h := @finite_unit_atom_subset_integral R X H hH F f
  (fun x _ => @hausdorff_zero_every_set_measurable R IT [set x])
  (fun x _ => @hausdorff_zero_singleton R IT x).
rewrite big_seq_fsetE in h.
apply: (measure_integral_graph_equivalent _ h) => x t.
rewrite real_total_integrand_graph.
have [hx|hx] := boolP (x \in F).
- by rewrite (@partial_function_zero_extension_on X (extended_real_line R)
    0%E B (real_total_integrand f) x t hx) real_total_integrand_graph.
rewrite (@partial_function_zero_extension_off X (extended_real_line R)
  0%E B (real_total_integrand f) x t (negP hx)) (@hOff x (negP hx)).
split; exact: esym.
Qed.

(** Source for [nu_zero_point_sum_variation]: exact ambient
    variation of the signed point sums in Federer 4.2.26, p. 430. *)
Lemma nu_zero_point_sum_variation
    (hP : @is_integration_representable_current R h2 n 0%N U hU
      nu_zero_point_sum) :
  @CurrentOpenAmbientVariation.value R h2 n 0%N U hU nu_zero_point_sum hP =
    measure_with_density H
      (real_total_integrand (fun x => VN (nu_zero_point_density x))).
Proof.
have hOff x : ~ B x -> nu_zero_point_density x = 0.
  by rewrite /nu_zero_point_density; case: ifP => // hx hNot; case: (hNot hx).
have hH := @hausdorff_measure_is_measure R IT 0%N.
have hB := @hausdorff_zero_every_set_measurable R IT B.
have hFinite : (H B < +oo)%E.
  by rewrite hausdorff_zero_counting_measure counting_measure_finite ltry.
have hRect := @finite_hausdorff_zero_rectifiable R IT B hFinite.
have hBU : B `<=` U.
  by move=> x hx; exact: smooth_compact_in_domain K x (@hFK x hx).
have hPointRect := nu_zero_point_sum_rectifiable.
have hCompact := rectifiable_current_compact_support (ex_intro _ K hPointRect).
pose g := fun x => (nu_zero_point_density x : real_norm_metric_space hVN).
have hMeas : is_measure_measurable_function H (partial_function_total g).
  constructor; last by move=> A _; exact: hausdorff_zero_every_set_measurable.
  rewrite partial_function_total_domain.
  exact: measure_almost_everywhere_true hH.
have hNormIntegral := @nu_zero_point_integral (fun x => VN (g x))
  (fun x hx => eq_trans (congr1 VN (@hOff x hx)) (real_seminorm_zero hVN.1)).
have [D hD] := rational_dense_subspace_exists
  (@current_multivector_mass_separable R h2 n 0%N).
have hLp := @separable_vector_summable_norm_lone R X V VN hVN D hD H hH g _
  hMeas hNormIntegral.
have hAction :
    @is_current_rectifiable_source R h2 n 0%N U hU g nu_zero_point_sum.
  move=> phi.
  pose f x := pairing (g x) (ev phi x).
  have hI := @nu_zero_point_integral f (fun x hx =>
    eq_trans (congr1 (fun v => pairing v (ev phi x)) (@hOff x hx))
      (bil0l (@pairing_bilinear R X R^o 0%N) (ev phi x))).
  have e : cv nu_zero_point_sum phi = \sum_(i : F) f (val i).
    rewrite /nu_zero_point_sum current_value_finite_sum.
    apply: eq_bigr => i _.
    rewrite current_value_scale dirac_current_evaluation /f /g.
    rewrite /nu_zero_point_density (valP i)
      (bilZl (@pairing_bilinear R X R^o 0%N)).
    by rewrite current_scalar_multivector_unit_pairing.
  by rewrite e.
exact: (@nu_representative_carrier_variation R h2 n 0%N U hU
  B g nu_zero_point_sum hP hB hRect hBU hOff hCompact hLp hAction).
Qed.
End NuRepresentativeZeroPoints.
