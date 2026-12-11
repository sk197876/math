(** Federer (1969), 4.5.9(16),(17), p. 490. Apply the 4.5.6
    characteristic carrier laws to the actual normal level boundaries
    furnished by (12), then apply the countable good-level argument. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric EuclideanBlockLinearMaps
  HilbertFormCompactness CurrentSpaces
  CurrentBoundary CurrentIntegrationCriterion CurrentAmbientVariation
  CurrentOpenRestrictionIdentity EuclideanCharacteristicCurrent
  OpenEuclideanCharacteristicCurrent LocallyRectifiableCurrentRepresentation
  IntegralCurrentClassesUP IntegralCurrentLocalClasses TopologicalGroupUP
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  HausdorffMeasure MetricDensities MetricDensityZero PartialFunctionUP
  EuclideanLebesgueDimensions LebesgueScalarMeasure RectifiableSetUP
  NormalTopSlab NormalTopCoefficient SubgraphCurrentHead
    SubgraphCurrentStatement
  SubgraphHeightSliceGeometry SubgraphHeightLevelPushforward
  SubgraphHeightSliceEndpoint GaussGreenExteriorNormal
  SubgraphCoreLevelCarrier SubgraphCoreJumpCover.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreJumpEndpoint.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable j : nat.
Local Notation n := j.+1.
Local Notation A := (R_n R n).
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R (n+1))).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation H := (@hausdorff_measure R Z j).
Local Notation hFull := (fun (x : A) (_ : True) =>
  @norm_full_domain_interior R A NX x).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation p := (@normal_top_projection R n).
Local Notation h := (@normal_top_height R n).
Local Notation i := (@euclidean_first_injection R n 1).
Variable f : A -> R.
Variable T : @current_space R h2 n setT hV n.
Hypothesis hHyp : @subgraph_current_hypotheses R h2 n T f.
Local Notation hF := (let: And3 hMeas _ _ := hHyp in hMeas).
Local Notation lo := (subgraph_current_lower f).
Local Notation hi := (subgraph_current_upper f).
Local Notation E := (subgraph_current_jump f).
Local Notation G := (subgraph_current_region f).
Local Notation Q s := (@subgraph_height_superlevel R n f s).
Local Notation hQ s := (@subgraph_height_superlevel_measurable R n f s hF).
Local Notation B s := [set x : Z | exists u : Z,
  @is_gauss_green_exterior_normal R n (Q s) x u].
Local Notation C m hI := (@current_space R h2 n setT hI m).
Local Notation LR hI := (@is_locally_rectifiable_current R h2 n setT hI j).
Local Notation Rep := (@is_integration_representable_current R h2 n j
  setT hFull).
Local Notation D s := (@current_boundary R h2 n j setT hFull
  (@euclidean_characteristic_current R h2 n (Q s) (hQ s))).
Local Notation gamma s hD := (@current_ambient_variation R h2 n j (D s) hD).
Local Notation dW W := (@metric_density R Z n (measure_restrict Leb W)).
Local Notation M s := [set x : Z |
  (0 < upper_metric_density n (measure_restrict Leb (Q s)) x)%E /\
  (0 < upper_metric_density n (measure_restrict Leb (~` Q s)) x)%E].

(** Source for [subgraph_core_level_boundary_locally_rectifiable]:
    the superlevel characteristic boundary used on p. 490 is
    exactly the canonical full-space boundary. Transfer the signed
    conclusion of (12) and retain the original current. *)
Lemma subgraph_core_level_boundary_locally_rectifiable :
  measure_almost_everywhere (@lebesgue_scalar_measure R) [set s | LR hFull (D
    s)].
Proof.
apply: (measure_almost_everywhere_mono (lebesgue_scalar_is_measure R) _
  (@federer_4_5_9_12 R h2 j f T hHyp))=> s [_ hs].
pose P hI := LR hI (@current_boundary R h2 n j setT hI
  (@open_euclidean_characteristic_current R h2 n setT hI (Q s) (hQ s))).
have hP : P hV.
  have hNeg := @TopologicalGroupUP.subgroup_inv (C j hV) (fun U V => U + V)
    (fun U => - U) 0 (LR hV) (@locally_rectifiable_current_subgroup
      R h2 n j setT hV) _ hs.
  by rewrite opprK in hNeg.
have e : hV = hFull := Prop_irrelevance _ _.
rewrite e /P /open_euclidean_characteristic_current
  current_open_restriction_identity in hP.
exact hP.
Qed.

(** Source for [subgraph_core_jump_cover_of_characteristic_carrier]:
    Federer 4.5.9(16),(17), p. 490, from (12) and the original
    characteristic carrier and complement-phase identities of 4.5.6. *)
Theorem subgraph_core_jump_cover_of_characteristic_carrier :
  (forall s (hD : Rep (D s)),
    gamma s hD = measure_restrict H (B s) /\
    measure_almost_everywhere_on H (~` B s) [set x : Z |
      partial_function_graph (dW (Q s)) x 0%E \/
      partial_function_graph (dW (~` Q s)) x 0%E]) ->
  is_countably_measure_m_rectifiable H j E /\
  measure_almost_everywhere_on H E [set b : Z | exists u : Z,
    NX u = 1 /\
    (forall s : R, (lo b < s%:E < hi b)%E ->
      @is_gauss_green_exterior_normal R n (Q s) b u) /\
    (forall a : X, p a = b -> (lo b < (h a)%:E < hi b)%E ->
      @is_gauss_green_exterior_normal R (n+1) G a (i u))].
Proof.
move=> hGG.
apply: (@subgraph_core_jump_cover_of_good_levels R j f hF
  [set s | LR hFull (D s)] subgraph_core_level_boundary_locally_rectifiable).
move=> s hs.
have hD := @locally_rectifiable_current_representable R h2 n j setT hFull
  (D s) hs.
have [eVariation hPhase] := hGG s hD.
split.
- exact: (@subgraph_core_level_carrier_rectifiable R h2 n j (D s) hD
    (B s) hs eVariation).
apply: (@measure_null_subset R Z H (@hausdorff_measure_is_measure R Z j)
  _ _ _ hPhase).
move=> x [[hLeft hRight] hNoNormal]; split; first exact hNoNormal.
move=> [h0|h0].
- have e := (@metric_density_zero_iff_upper_zero R Z n
    (measure_restrict Leb (Q s)) x
    (measure_restrict_is_measure (euclidean_lebesgue_is_measure R n) (Q s))).1
      h0.
  by rewrite e ltxx in hLeft.
have e := (@metric_density_zero_iff_upper_zero R Z n
  (measure_restrict Leb (~` Q s)) x
  (measure_restrict_is_measure (euclidean_lebesgue_is_measure R n) (~` Q s))).1
    h0.
by rewrite e ltxx in hRight.
Qed.
End SubgraphCoreJumpEndpoint.
