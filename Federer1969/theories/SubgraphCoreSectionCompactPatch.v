(** Federer (1969), 4.5.9 (14), p. 493. On a patch with unit
    Hausdorff variation, the compact slice has the corresponding
    literal Hausdorff fibre variation, using 4.3.8 and 2.10.25. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading SmoothCompactSet
  CurrentSpaces CurrentCoefficientNorms CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed CurrentRectifiableFieldUP
  CurrentRectifiableSourceUP CurrentRectifiableSimpleDensityFlat
  HausdorffMeasure EuclideanHausdorffLebesgue EuclideanLebesgueDimensions
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MeasureNullModification MeasureDensity MeasureSubsetIntegral
  MeasureUpperAlmostEquality RealFiniteDensityIntegral
  RadonBorelRegularity BorelRegularMeasureUP
  MeasurableRectifiableCarrierRadon
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  SummableRealFunctionUP RectifiableCoareaRemainders RectifiableSetUP
  MappingMultiplicity LipschitzUP MapSliceDefinition
  SubgraphCoreSectionCompactSlice.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreSectionCompactPatch.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N d : nat.
Local Notation m := (d + 1)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R N)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R 1)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation H r := (@hausdorff_measure R X r).
Local Notation hH r := (@hausdorff_measure_is_measure R X r).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R 1).
Local Notation VN r := (@current_vector_mass R h2 N r).
Local Notation U := (@setT X).
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C r := (@current_space R h2 N U hU r).
Local Notation rep := (@is_integration_representable_current R h2 N d U hU).
Local Notation gamma T hT :=
  (@CurrentOpenAmbientVariation.value R h2 N d U hU T hT).
Variable K : smooth_compact_set hNX U.
Variable xi : X -> exterior_power X m.
Hypothesis hXi : @is_current_rectifiable_field R h2 N m U K xi.
Variable T : C m.
Hypothesis hT : @is_current_rectifiable_source R h2 N m U hU xi T.
Variable F : X -> Y.
Hypothesis hLip : is_metric_lipschitz setT F.
Hypothesis hLocal : @is_locally_metric_lipschitz R XT YT U F.
Local Notation K0 := (current_rectifiable_field_locus xi).
Local Notation hFlat := (@current_rectifiable_simple_density_flat R h2 N m
  U hU K xi T hXi hT).
Local Notation sl := (@map_slice R h2 N 1 d U hU F hLocal T hFlat).
Local Notation B y := (mapping_fibre F K0 y).

(** Source for [subgraph_core_section_compact_patch]: the local
    form of the fibre calculation in Federer 4.5.9 (14), p. 493.
    The fibre of the Hausdorff-null mismatch is null for almost
    every height, simultaneously for all sets in the patch. *)
Lemma subgraph_core_section_compact_patch (Z : set Y) (W D : set X) :
  @is_measure_m_rectifiable R Y (@hausdorff_measure R Y 1) 1 Z ->
  measure_measurable (@hausdorff_measure R Y 1) Z ->
  (forall x, K0 x -> Z (F x)) ->
  measure_almost_everywhere_on (H m) W [set x |
    (K0 x <-> D x) /\ (K0 x -> VN m (xi x) = 1)] ->
  measure_almost_everywhere Leb [set y : Y | exists hSl : rep (sl y),
    forall A : set X, A `<=` W ->
      gamma (sl y) hSl A = H d (A `&` mapping_fibre F D y)].
Proof.
move=> hZR hZM hRange hUnit.
pose E := W `\` [set x | (K0 x <-> D x) /\ (K0 x -> VN m (xi x) = 1)].
have hNull : H m E = 0%E := hUnit.
have hDim : (1 <= m)%N by rewrite addn1.
have hBad := @rectifiable_coarea_null_source_remainder R N 1 m 1 F E
  hDim hLip hNull.
have eH : @hausdorff_measure R Y 1 = Leb.
  apply: funext => D'.
  exact: (@euclidean_hausdorff_spherical_lebesgue R 1 D').1.
rewrite eH addnK in hBad.
have hP := @subgraph_core_section_compact_slice R h2 N d hU K xi hXi T hT
  F hLip hLocal Z hZR hZM hRange.
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hBad hP))
  => y [hy [hRect [hMeas [hSl eSl]]]].
exists hSl => A hAW.
pose mu := measure_restrict (H d) (B y).
have hm := measure_restrict_is_measure (hH d) (B y).
have hReg := @radon_borel_regular R X mu hm
  (@measurable_rectifiable_carrier_radon R N d (B y) hMeas hRect).
have hNoBad : measure_almost_everywhere mu (~` mapping_fibre F E y).
  rewrite /measure_almost_everywhere setCK /mu /measure_restrict.
  apply: (@measure_null_subset R X (H d) (hH d) _
    (mapping_fibre F E y) _ hy).
  by move=> x [].
have hGood x : A x -> F x = y -> ~ mapping_fibre F E y x ->
    (K0 x <-> D x) /\ (K0 x -> VN m (xi x) = 1).
  move=> hx hFY hNot; apply: contrapT => hn; apply: hNot.
  split; last exact: hFY.
  by split; first exact: hAW x hx.
pose f := real_total_integrand (fun x => VN m (xi x)).
pose g := real_total_integrand (fun _ : X => (1 : R)).
have hEq : measure_almost_equal mu (partial_function_zero_extension 0 A f)
    (partial_function_zero_extension 0 A g).
  have hOn : measure_almost_everywhere mu (B y).
    rewrite /measure_almost_everywhere /mu /measure_restrict setICr.
    exact: measure_empty (hH d).
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_and hm hOn hNoBad)) => x [[hxB hxY] hn].
  case: (pselect (A x)) => hx; last first.
  - exists 0%E; split; apply/partial_function_zero_extension_graph;
      right; by split.
  exists (1 : R)%:E; split; apply/partial_function_zero_extension_graph;
    left; split=> //.
  - apply/real_total_integrand_graph.
    by rewrite ((hGood x hx hxY hn).2 hxB).
  by apply/real_total_integrand_graph.
rewrite eSl; change (measure_with_density mu f A =
  H d (A `&` mapping_fibre F D y)).
have e : measure_with_density mu f A = measure_with_density mu g A.
  rewrite (measure_with_density_laws mu f A)
    (measure_with_density_laws mu g A) /measure_subset_upper_integral.
  exact: (@measure_upper_integral_almost_equal R X mu hm _ _ hEq).
rewrite e (@regular_measure_unit_density_value R X mu _ hm
  (borel_regular_is_regular hm hReg) (measure_with_density_laws mu g) A).
rewrite /mu /measure_restrict setIC.
apply: (@measure_null_modification_value R X (H d) (hH d) _ _ _ hy).
move=> x hn; split=> [[hx [hxB hxY]] | [hx [hxD hxY]]]; split=> //; split=> //.
- exact: (hGood x hx hxY hn).1.1 hxB.
exact: (hGood x hx hxY hn).1.2 hxD.
Qed.

End SubgraphCoreSectionCompactPatch.
