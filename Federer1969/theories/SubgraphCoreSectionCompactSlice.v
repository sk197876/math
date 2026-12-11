(** Federer (1969), 4.5.9 (14), p. 493. For a compact rectifiable
    representative the original variation of the height slice is
    Hausdorff measure on the actual fibre with the source mass weight. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading SmoothCompactSet CurrentSpaces
  CurrentSupportGeometry CurrentCoefficientNorms CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed CurrentRectifiableFieldUP
  CurrentRectifiableFieldLocus CurrentRectifiableSourceUP
  CurrentRectifiableSourceSupport CurrentRectifiableSimpleDensityFlat
  HausdorffMeasure EuclideanHausdorffLebesgue EuclideanLebesgueDimensions
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureFiniteClosure MeasureRestriction MeasureDensityUP MeasureDensity
  MeasureDensityTransfer PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourceRestriction SummableRealFunctionUP
  PartialMappingMultiplicity RectifiableCoareaUP RectifiableSetUP
  RectifiableElementary RectifiableFiniteHausdorffMass MappingMultiplicity
  LipschitzUP MapSliceDefinition MapSliceSliceLaws MapSliceLocalFlat
  SliceRectifiableTwoEndpoint SliceRectifiableTwoCoarea
  SliceRectifiableTwoFibre SliceRectifiableTwoMassFibre
  SubgraphCoreSectionFibreNorm SubgraphCoreSectionSourceVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreSectionCompactSlice.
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
Local Notation H1 := (@hausdorff_measure R Y 1).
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
Local Notation W := (current_rectifiable_field_locus xi).
Local Notation ff := (slice_rectifiable_fibre_field h2 xi F).
Local Notation hFlat := (@current_rectifiable_simple_density_flat R h2 N m
  U hU K xi T hXi hT).
Local Notation sl := (@map_slice R h2 N 1 d U hU F hLocal T hFlat).
Local Notation B y := (mapping_fibre F W y).

(** Source for [subgraph_core_section_compact_slice]: the exact
    fibre variation from 4.3.8(2),(3), pp. 444–445, in the proof
    of Federer 4.5.9 (14), p. 493. Part 3.2.22(2) supplies
    measurable rectifiable fibres for the original measure. *)
Lemma subgraph_core_section_compact_slice (Z : set Y) :
  @is_measure_m_rectifiable R Y H1 1 Z -> measure_measurable H1 Z ->
  (forall x, W x -> Z (F x)) ->
  measure_almost_everywhere Leb [set y : Y |
    @is_measure_m_rectifiable R X (H d) d (B y) /\
    measure_measurable (H d) (B y) /\ exists hSl : rep (sl y),
      gamma (sl y) hSl = measure_with_density (measure_restrict (H d) (B y))
        (real_total_integrand (fun x => VN m (xi x)))].
Proof.
move=> hZR hZM hRange.
have hN := @subgraph_core_section_fibre_norm R h2 N d U hU K xi hXi
  F hLip hLocal Z hZR hZM hRange.
have hA := @map_slice_exists_almost R h2 N 1 d U hU F hLocal T hFlat.
have hSource := @federer_4_3_8_2 R h2 N 1 d U hU K xi hXi T hT F hLocal.
have [Z' [_ [hCover hC]]] := @slice_rectifiable_two_coarea R h2 N 1 d U hU
  K xi hXi F hLocal.
have hRect := (measure_almost_everywhere_on_implication _ _ _).1
  (rectifiable_coarea_fibre_law hC).
have eH : H1 = Leb.
  apply: funext => D; exact: (@euclidean_hausdorff_spherical_lebesgue R 1 D).1.
rewrite eH addnK in hRect.
have hG : measure_almost_everywhere Leb [set y : Y |
    @is_measure_m_rectifiable R X (H d) d (B y) /\
    measure_measurable (H d) (B y)].
  apply: (measure_almost_everywhere_mono hLeb _ hRect) => y hy.
  change (@is_measure_m_rectifiable R X (H d) d (B y) /\
    measure_measurable (H d) (B y)).
  case: (pselect (Z' y)) => hZ'.
  - exact: hy hZ'.
  have e : B y = set0.
    apply/seteqP; split=> x; last by move=> [].
    move=> [hx hxY]; apply: hZ'; apply: hCover.
    by exists x.
  rewrite e; split.
  - exact: (@rectifiable_hausdorff_measure_rectifiable R d N set0
      (@rectifiable_empty R X d)).
  exact: (measure_null_measurable (hH d) (measure_empty (hH d))).
have hSpt := @current_rectifiable_source_support R h2 N m U hU K xi T hXi hT.
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hG (measure_almost_everywhere_and hLeb
    hN (measure_almost_everywhere_and hLeb hA hSource))))
  => y [[hyR hyM] [hyN [hyA hySource]]].
split; first exact: hyR.
split; first exact: hyM.
have hUSt := @federer_4_3_1_slice_support R h2 N 1 U hU F hLocal d T hFlat
  y (sl y) hyA.
have hCompact := @current_support_compact_bound R h2 N d U hU K (sl y)
  (fun x hx => hSpt x (hUSt x hx).2).
have hOff x : ~ B y x -> ff y x = 0.
  move=> hx; apply/eqP/negP => /negP hNZ; apply: hx.
  exact: (@slice_rectifiable_two_fibre_vanish R h2 N 1 d xi F y x hNZ).
have hOffK x : ~ smooth_compact_carrier K x -> ff y x = 0.
  move=> hx; apply: hOff => hBx; apply: hx.
  exact: (@current_rectifiable_locus_in_compact R h2 N m U K xi hXi x hBx.1).
have hOffB : measure_almost_everywhere (H d) [set x | ~ B y x -> ff y x = 0].
  apply: (measure_almost_everywhere_mono (hH d) _
    (measure_almost_everywhere_true (hH d))) => x _.
  exact: hOff x.
have [hSl eSl] := @subgraph_core_section_source_variation R h2 N d hU K (B y)
  (ff y) (sl y) hyR hyM hOffK hOffB hySource hCompact.
exists hSl.
pose mu := measure_restrict (H d) (B y).
have hMu := measure_restrict_is_measure (hH d) (B y).
have hEq : measure_almost_equal mu
    (real_total_integrand (fun x => VN d (ff y x)))
    (real_total_integrand (fun x => VN m (xi x))).
  rewrite /measure_almost_equal /measure_almost_everywhere
    /mu /measure_restrict.
  apply: (measure_null_subset (hH d) _ hyN) => x [hxB hxNot] hxG.
  apply: hxNot.
  exists (VN m (xi x))%:E; split; last by apply/real_total_integrand_graph.
  apply/real_total_integrand_graph.
  change (VN d (ff y x) = if pselect (B y x) then VN m (xi x) else 0) in hxG.
  move: hxG; case: pselect => hCase eVN; first by rewrite eVN.
  exfalso; exact: hCase hxB.
rewrite eSl; apply: funext => A.
exact: (@measure_density_unique R X mu _ _ _
  (measure_density_almost_equal hMu (measure_with_density_laws mu _) hEq)
  (measure_with_density_laws mu _) A).
Qed.

End SubgraphCoreSectionCompactSlice.
