(** Federer (1969), 4.5.6, pp. 478–479. The simple oriented
    tangent plane of the actual boundary is read on a compact
    rectifiable germ, using the original orientation and density. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric
  HilbertFormCompactness ExteriorGrading ExteriorNorm SimpleElementary
  AssociatedSubspace ModuleQuotient
  EuclideanLebesgueHaar CountableBaseLindelof InnerNormTopologyAdapters
  CurrentSpaces CurrentSupportGeometry CurrentWholeSupportClosed
  CurrentIntegrationCriterion
  CurrentFiniteMassRepresentation CurrentOrientationSealed
  CurrentRepresentableLinear
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  EuclideanFullDomainMeasure IntegralCurrentClassesUP
  IntegralCurrentUnionInclusions
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MetricDensities AdmissibleDeformationRectifiableLocal
  PositiveRadiusLimitCongruence
  MeasureApproximateTangentUP PartialFunctionUP HausdorffMeasure
  CurrentTangentDataGerm
  GaussGreenCompactTangentOrientation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenLocallyRectifiableOrientation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation hInner := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hInner).
Local Notation hNX := (inner_norm_real_norm hInner).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space hInner).
Local Notation F := (@setT X).
Local Notation hF := (fun (x : X) (_ : True) => @norm_full_domain_interior R X
  NX x).
Local Notation C := (@current_space R h2 n F hF m).
Local Notation V := (exterior_power X m).
Local Notation H := (@hausdorff_measure R IT m).
Local Notation hH := (@hausdorff_measure_is_measure R IT m).
Local Notation Rep := (@is_integration_representable_current R h2 n m F hF).
Local Notation O Q hQ := (@CurrentOrientation.value R h2 n m F hF Q hQ).
Local Notation G Q hQ := (@CurrentOpenAmbientVariation.value R h2 n m F hF Q
  hQ).
Local Notation E Q hQ := [set x : XT | (0 < @upper_metric_density R XT m (G Q
  hQ) x)%E].
Local Notation pt x := (@euclidean_full_domain_point R n x).
Local Notation spt := (@current_support R h2 n F hF m).
Local Notation Rect := (@is_rectifiable_current R h2 n F hF m).

(** Source for [gauss_green_orientation_on_germ]:
    At positive density, locally equal currents have the same unit
    orientation. This transfers the compact tangent computation to
    the locally rectifiable boundary in Federer 4.5.6, p. 479. *)
Local Lemma gauss_green_orientation_on_germ (T Q : C) (hT : Rep T) (hQ : Rep Q)
    (x : X) (v w : V) (q : R) :
  ~ spt (T-Q) x -> 0 < q ->
  partial_function_graph (O T hT) (pt x) v -> partial_function_graph (O Q hQ)
    (pt x) w ->
  partial_function_graph (@metric_density R XT m (G Q hQ)) x q%:E -> v = w.
Proof.
move=> hGerm hq hv hw hD.
have [eU eL _] := @current_tangent_germ_density_data R h2 n m T Q hT hQ x hGerm.
have hDT : partial_function_graph (@metric_density R XT m (G T hT)) x q%:E.
  by rewrite metric_density_graph eU eL -metric_density_graph.
have e := @current_tangent_germ_weighted_orientation R h2 n m T Q hT hQ x hGerm
  q v w hDT hD hv hw.
have := congr1 (fun z : V => q^-1 *: z) e.
by rewrite /= !scalerA mulVf ?gt_eqF // !scale1r.
Qed.

(** Source for [gauss_green_local_tangent_orientation]: the
    actual tangent information used in Federer 4.5.6, p. 479,
    at almost every point of positive upper boundary density. *)
Theorem gauss_green_local_tangent_orientation (hm : (0 < m)%N) (T : C) (hT : Rep
  T) :
  @is_locally_rectifiable_current R h2 n F hF m T ->
  measure_almost_everywhere_on H (E T hT)
    [set x : XT | forall v : V, partial_function_graph (O T hT) (pt x) v ->
      [ /\ simple v, exterior_norm h2 hInner v = 1 &
        measure_approximate_tangent_cone hNX (G T hT) m x = [set z |
          FedererSimple.T v z] ]].
Proof.
move=> hTR.
pose Family := [set W : set IT | @open IT W /\
  exists Q : C, Rect Q /\ W `<=` ~` spt (T-Q)].
have hCov : (@setT IT) `<=` \bigcup_(W in Family) W.
  move=> x _; have [Q [hQR hx]] := @hTR x Logic.I.
  exists (~` spt (T-Q)); last exact hx.
  split.
  - apply: (inner_norm_openP hInner _).2.
    exact: closed_openC (@current_whole_support_closed R h2 n m hF (T-Q)).
  by exists Q; split.
have [B hB] := euclidean_countable_open_base R n.
have [F' [hFamily [hC hCover]]] := @countable_base_open_subcover IT B setT
  Family hB
  (fun W hW => hW.1) hCov.
pose Good := [set x : XT | forall v : V, partial_function_graph (O T hT) (pt x)
  v ->
  [ /\ simple v, exterior_norm h2 hInner v = 1 &
    measure_approximate_tangent_cone hNX (G T hT) m x = [set z | FedererSimple.T
      v z] ]].
pose Bad := E T hT `\` Good.
have hNull W : F' W -> H (W `&` Bad) = 0%E.
  move=> hW; have [_ [Q [hQR hQW]]] := hFamily W hW.
  have hQ := current_finite_mass_representation
    (rectifiable_current_is_flat_finite_mass hQR).2.
  have hAlmost := @gauss_green_compact_tangent_orientation R h2 n m hm Q hQ hQR.
  apply: (measure_null_subset hH _ hAlmost)=> x [hx [hE hBad]].
  have [eU _ eCone] := @current_tangent_germ_density_data R h2 n m
    T Q hT hQ x (hQW x hx).
  split.
  - change (is_true (0 < @upper_metric_density R XT m (G T hT) x)%E) in hE.
    by rewrite eU in hE.
  move=> [w [q [hq [hSimple [hUnit [hw [hD hCone]]]]]]].
  apply: hBad=> v hv.
  have ew := @gauss_green_orientation_on_germ T Q hT hQ x v w (q%:R)
    (hQW x hx) (ltac:(by rewrite ltr0n)) hv hw hD.
  by rewrite ew eCone; split.
apply: (measure_null_subset hH _ (measure_null_countable_union hH hC hNull)).
move=> x hx; have [W hW hxW] := hCover x Logic.I.
by exists W; last split.
Qed.
End GaussGreenLocallyRectifiableOrientation.
