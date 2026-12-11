(** Federer (1969), 4.5.9 (14), p. 493. Use a countable open
    covering by compact rectifiable representatives to identify the
    original ambient slice variation on every set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric InnerOwnNormTopology
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentEvaluation CurrentSupportGeometry CurrentSupportAgreement
  CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws CurrentAmbientVariation
  IntegralCurrentClassesUP FlatCurrentsUP EuclideanLebesgueDimensions
  CountableBaseLindelof CountableFamilyEnumeration EuclideanNormCountableBase
  HausdorffMeasure HausdorffClosedCoverAgreement BorelRegularMeasureUP
  TopologicalBorel RadonMeasureUP RadonBorelRegularity
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MappingMultiplicity LipschitzUP MapSliceLocalFlat
  SubgraphCoreSectionLocal SubgraphCoreSectionCountableCover.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreSectionMeasure.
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
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R 1).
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
Variable S : C m.
Hypothesis hSFlat : @is_locally_flat_current R h2 N m U hU S.
Local Notation sl := (@map_slice_local R h2 N 1 d U hU F hLocal S hSFlat).

(** Source for [subgraph_core_section_measure]: the almost-everywhere
    Hausdorff fibre variation implicit in Federer 4.5.9 (14), p. 493.
    The local representation witnesses are selected from (4). One
    conull set covers all the local identities and all ambient tests. *)
Lemma subgraph_core_section_measure (B : set X) (hS : rep m S) :
  gamma m S hS = measure_restrict (H m) B ->
  @is_locally_rectifiable_current R h2 N U hU m S ->
  measure_almost_everywhere Leb [set y : Y | rep d (sl y)] ->
  measure_almost_everywhere Leb [set y : Y | exists hSl : rep d (sl y),
    forall A : set X, gamma d (sl y) hSl A = H d (A `&` mapping_fibre F B y)].
Proof.
move=> hVar hRect hRepr.
pose agree (W : set XT) (P : C m) := forall phi : D m,
  spt m phi `<=` W -> cv m S phi = cv m P phi.
pose G := [set W : set XT | open W /\ exists P : C m,
  @is_rectifiable_current R h2 N U hU m P /\ agree W P].
have hCover : setT `<=` \bigcup_(W in G) W.
  move=> x _; have [P [hP hSpt]] := hRect x Logic.I.
  have [W [hW [hxW [_ hAgree]]]] := @current_agreement_near_point
    R h2 N m U hU S P x Logic.I hSpt.
  exists W; last exact: hxW.
  split; first exact: hW.
  by exists P.
have [Base hBase] := @euclidean_norm_countable_open_base R N.
have [G' [hG' [hCount hCover']]] := @countable_base_open_subcover XT Base
  setT G hBase (fun W (h : G W) => h.1) hCover.
have hNonempty : exists W, G' W.
  by have [W hGW _] := hCover' (0 : XT) Logic.I; exists W.
have [W eW] := @countable_nonempty_family_enumeration XT
  [the choiceType of set XT] G' (fun W => W) hCount hNonempty.
have hWG' i : G' (W i).
  have hx : (W @` setT) (W i) by exists i.
  by move: hx; rewrite eW; move=> [A hA <-].
have hWG i : G (W i) := hG' _ (hWG' i).
have eCover : (\bigcup_i W i) = setT.
  apply/seteqP; split=> x; first by [].
  move=> hx; have [O hO hOx] := hCover' x hx.
  have hImage : ((fun A : set XT => A) @` G') O by exists O.
  rewrite -eW in hImage; have [i _ eI] := hImage.
  exists i; first exact: Logic.I.
  by rewrite eI.
have [P hP] := choice (fun i => (hWG i).2).
pose Q i := [set y : Y | forall hSl : rep d (sl y), forall A : set X,
  A `<=` W i -> gamma d (sl y) hSl A = H d (A `&` mapping_fibre F B y)].
have hAE := @measure_almost_everywhere_countable R Y nat Leb hLeb setT Q
  (countableP _) (fun i _ => @subgraph_core_section_local R h2 N d hU F hLip
    hLocal B S hS hSFlat (P i) (W i) hVar (hP i).1 (hWG i).1 (hP i).2).
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hRepr hAE)) => y [hy hAll].
exists hy.
pose mu := gamma d (sl y) hy.
pose nu := measure_restrict (H d) (mapping_fibre F B y).
have hm := @current_open_ambient_variation_measure R h2 N d U hU (sl y) hy.
have hH := @hausdorff_measure_is_measure R X d.
have hNu := measure_restrict_is_measure hH (mapping_fibre F B y).
have hMuRad : @is_radon_measure R XT mu.
  have hEqual (h : forall x, U x -> norm_domain_interior NX U x)
      (Q' : @current_space R h2 N U h d)
      (hQ' : @is_integration_representable_current R h2 N d U h Q') :
      @is_radon_measure R XT
        (@CurrentOpenAmbientVariation.value R h2 N d U h Q' hQ').
    have e : h = (fun (x : X) (_ : U x) =>
      @norm_full_domain_interior R X NX x) := Prop_irrelevance _ _.
    subst h; rewrite current_open_ambient_variation_actual.
    exact: (@current_ambient_variation_laws R h2 N d Q' hQ').2.
  exact: (hEqual hU (sl y) hy).
have hMuB := radon_borel_regular hm hMuRad.
have hHB := @hausdorff_measure_borel_regular R X d.
have hNuB A (hA : @borel_set XT A) : measure_measurable nu A.
  apply: measure_restrict_measurable.
  apply: (borel_regular_borel_measurable hH hHB).
  exact: (inner_own_norm_borel_iff (@euclidean_inner_productP R N) A).2 hA.
have hEqualPatch i (A : set XT) (hA : A `<=` W i) : mu A = nu A.
  rewrite /mu /nu /measure_restrict (setIC (mapping_fibre F B y) A).
  exact: (hAll i Logic.I hy A hA).
have e := @subgraph_core_section_countable_cover R XT mu nu W hm hNu
  (fun A hA => borel_regular_borel_measurable hm hMuB hA) hNuB
  (fun i => (hWG i).1) eCover hEqualPatch.
move=> A; have eA := congr1 (fun t => t A) e.
by rewrite /mu /nu /measure_restrict (setIC (mapping_fibre F B y) A) in eA.
Qed.

End SubgraphCoreSectionMeasure.
