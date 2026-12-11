(** Federer (1969), 4.5.9 (14), p. 493. Use a compact rectifiable
    representative of the locally rectifiable current on an open
    patch. Its slice has the exact Hausdorff fibre variation there. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormCompactFunctionBound OpenLocalLipschitzCompact
  InnerNorm InnerMetric InnerNormedTopology HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading SmoothCompactSet
  CurrentSpaces CurrentEvaluation CurrentCoefficientNorms CurrentSupportGeometry
  CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed
  IntegralCurrentClassesUP FlatCurrentsUP CurrentRectifiableFieldUP
  CurrentRectifiableFieldLocus CurrentRectifiableSimpleDensityFlat
  HausdorffMeasure EuclideanHausdorffLebesgue EuclideanLebesgueDimensions
  EuclideanLebesgueBoxes EuclideanAdditiveGroup EuclideanBoundedRectifiability
  CompactHausdorffMetric CompactSetDistanceProfile MetricSetDistanceBasic
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MappingMultiplicity LipschitzUP MapSliceDefinition MapSliceLocalFlat
  SubgraphCoreSectionRectifiableField SubgraphCoreSectionSourceVariation
  SubgraphCoreSectionCompactPatch SubgraphCoreSectionOpenGermVariation
  SubgraphCoreSectionSliceGerm SubgraphCoreSectionUnitCarrier.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreSectionLocal.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N d : nat.
Local Notation m := (d + 1)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R N)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R 1)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation H r := (@hausdorff_measure R X r).
Local Notation H1 := (@hausdorff_measure R Y 1).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R 1).
Local Notation VN r := (@current_vector_mass R h2 N r).
Local Notation U := (@setT X).
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C r := (@current_space R h2 N U hU r).
Local Notation D r := (@current_test_space R h2 N U hU r).
Local Notation cv r := (@current_value R h2 N U hU r).
Local Notation spt r := (@current_test_support R h2 N r U hU).
Local Notation rep r := (@is_integration_representable_current R h2 N r U hU).
Local Notation gamma r T hT :=
  (@CurrentOpenAmbientVariation.value R h2 N r U hU T hT).
Variable F : X -> Y.
Hypothesis hLip : is_metric_lipschitz setT F.
Hypothesis hLocal : @is_locally_metric_lipschitz R XT YT U F.
Local Notation lflat r := (@is_locally_flat_current R h2 N r U hU).
Local Notation lsl S hS := (@map_slice_local R h2 N 1 d U hU F hLocal S hS).

(** Source for [subgraph_core_section_local]: the localized
    calculation in Federer 4.5.9 (14), p. 493, using the original
    Hausdorff variation (5), the compact representatives of (4),
    and their actual slices in 4.3.8. *)
Lemma subgraph_core_section_local (B : set X) (S : C m)
    (hS : rep m S) (hSFlat : lflat m S) (P : C m) (W : set XT) :
  gamma m S hS = measure_restrict (H m) B ->
  @is_rectifiable_current R h2 N U hU m P -> open W ->
  (forall phi : D m, spt m phi `<=` W -> cv m S phi = cv m P phi) ->
  measure_almost_everywhere Leb [set y : Y |
    forall hY : rep d (lsl S hSFlat y), forall A : set X, A `<=` W ->
      gamma d (lsl S hSFlat y) hY A = H d (A `&` mapping_fibre F B y)].
Proof.
move=> hVar hP hW hAgree.
have hm : (0 < m)%N by rewrite addn1.
have [K [xi [hXi [hSource [hCompact hInt]]]]] :=
  @subgraph_core_section_rectifiable_field R h2 N m U hU P hm hP.
pose A0 := current_rectifiable_field_locus xi.
have hMeas := @current_rectifiable_locus_measurable R h2 N m U K xi hXi.
have hRect := current_rectifiable_field_rectifiable hXi.
have hK := @current_rectifiable_locus_in_compact R h2 N m U K xi hXi.
have hOff x : ~ A0 x -> xi x = 0.
  by move=> hx; apply/eqP/negP => /negP h; exact: hx h.
have hOffA : measure_almost_everywhere (H m) [set x | ~ A0 x -> xi x = 0].
  have hH := @hausdorff_measure_is_measure R X m.
  apply: (measure_almost_everywhere_mono hH _
    (measure_almost_everywhere_true hH)) => x _.
  exact: hOff x.
have [hRep hPvar] := @subgraph_core_section_source_variation R h2 N m hU
  K A0 xi P hRect hMeas (current_rectifiable_field_outside hXi)
  hOffA hSource hCompact.
have hSame := @subgraph_core_section_germ_variation R h2 N m U hU S P hS hRep
  W hW (fun _ _ => Logic.I) hAgree.
have hNonneg x : 0 <= VN m (xi x).
  exact: (real_seminorm_nonnegative
    (@current_vector_mass_real_norm R h2 N m).1 _).
have hUnit := @subgraph_core_section_unit_carrier R X (H m)
  (@hausdorff_measure_is_measure R X m) B A0 W (fun x => VN m (xi x)) hRect.2
  hNonneg hInt (fun A hAW => eq_trans (esym (congr1 (fun t => t A) hPvar))
    (eq_trans (esym (hSame A hAW)) (congr1 (fun t => t A) hVar))).
have [M [hM hBound]] := @norm_class_zero_compact_bounded R X Y NX NY hNX hNY
  U (smooth_compact_carrier K) F (smooth_compact_is_compact K)
  (smooth_compact_in_domain K)
  (@norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY U F hU hLocal).
pose L := [set y : Y | `|y - 0| <= M].
have hL : compact L /\ L !=set0.
  split; first exact: euclidean_closed_ball_compact.
  by exists 0; rewrite /L /= subr0 normr0 ltW.
pose L0 : compact_metric_set Y := exist _ L (mem_set hL).
pose Z := [set y | compact_set_distance_profile L0 y < 1].
have [_ [hZ hZR]] := @compact_distance_tube_rectifiable R 1 L0 1 ltr01.
have hZM : measure_measurable H1 Z.
  have eH : H1 = Leb.
    apply: funext => D'.
    exact: (@euclidean_hausdorff_spherical_lebesgue R 1 D').1.
  rewrite eH; exact: euclidean_borel_measurable hZ.
have hRange x : A0 x -> Z (F x).
  move=> hx; have hLx : L (F x).
    by rewrite /L /= subr0; exact: hBound x (hK x hx).
  rewrite /Z /= (metric_set_distance_member
    (compact_set_distance_profile_specification L0) hLx).
  exact: ltr01.
pose hPF := @current_rectifiable_simple_density_flat R h2 N m U hU
  K xi P hXi hSource.
pose hPL := @map_slice_flat_locally_flat R h2 N U hU m P hPF.
have hAt := @map_slice_exists_almost R h2 N 1 d U hU F hLocal P hPF.
have hGerm := @subgraph_core_section_slice_germ R h2 N d U hU F hLocal
  S P hSFlat hPL W hW (fun _ _ => Logic.I) hAgree.
have hPatch := @subgraph_core_section_compact_patch R h2 N d hU K xi hXi
  P hSource F hLip hLocal Z W B hZR hZM hRange hUnit.
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hPatch
    (measure_almost_everywhere_and hLeb hAt hGerm)))
  => y [[hy hExact] [hYAt hYGerm]] hY A hAW.
have eL := (@federer_4_3_1_slice_locally_flat_agreement R h2 N 1 d U hU F
  hLocal P hPF hPL y _ hYAt).2.
pose Py := @map_slice R h2 N 1 d U hU F hLocal P hPF y.
have eG : forall psi : D d, spt d psi `<=` W ->
    cv d (lsl S hSFlat y) psi = cv d Py psi.
  by move=> psi hPsi; rewrite /Py -eL; exact: hYGerm.
transitivity (gamma d Py hy A); last exact: hExact A hAW.
exact: (@subgraph_core_section_germ_variation R h2 N d U hU _ _ hY hy
  W hW (fun _ _ => Logic.I) eG A hAW).
Qed.

End SubgraphCoreSectionLocal.
