(** Federer (1969), 4.3.17(1), pp. 457–458. The compact theorem
    gives the stated locally rectifiable theorem using countably
    many open agreement germs. The orientation exceptions are
    measured by the actual ambient variation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology functions.
From Federer Require Import
  GrassmannAbbreviations EuclideanInnerProduct RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm InnerMetric
  HilbertFormCompactness InnerOwnNormTopology ExteriorGrading
  EuclideanLebesgueHaar CountableBaseLindelof CurrentSpaces CurrentDomain
  CurrentSupportGeometry CurrentWholeSupportClosed CurrentIntegrationCriterion
  CurrentFiniteMassRepresentation CurrentOrientationSealed
  CurrentOrientationAlmost CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP EuclideanFullDomainMeasure
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions HausdorffMeasure
  MeasureUP MeasureBasic MeasurePushforward MeasureAlmostUP MeasureAlmostBasic
  MetricDensities PartialFunctionUP CurrentTangentStatement
  CurrentTangentLocalMass CurrentTangentDataGerm
  CurrentTangentPositiveDensityCarrier
  InnerNormTopologyAdapters.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentLocalPassage.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation Rep := (@is_integration_representable_current R h2 n m
  Full hFull).
Local Notation Rect := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation LocalRect := (@is_locally_rectifiable_current R h2 n Full hFull
  m).
Local Notation H := (@hausdorff_measure R IT m).
Local Notation G T hT := (@CurrentOpenAmbientVariation.value
  R h2 n m Full hFull T hT).
Local Notation O T hT := (@CurrentOrientation.value
  R h2 n m Full hFull T hT).
Local Notation E T hT := [set x : XT |
  (0 < @upper_metric_density R XT m (G T hT) x)%E].
Local Notation Tangent T hT := (@current_has_original_tangent_limit
  R h2 n m T hT).

(** Source for [current_tangent_original_orientation_ambient]:
    The original normalized orienting field is defined almost everywhere for
    the actual ambient variation in 4.1.7. This supports Federer 4.3.17(1),
    pp. 457–458. *)
Lemma current_tangent_original_orientation_ambient (T : C) (hT : Rep T) :
  measure_almost_everywhere (G T hT) [set x : XT |
    exists v, partial_function_graph (O T hT)
      (@euclidean_full_domain_point R n x) v].
Proof.
rewrite /measure_almost_everywhere current_open_ambient_variation_actual
  /measure_pushforward.
have hConull := @current_orientation_domain_conull R h2 n m Full hFull T hT.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m Full hFull T hT)).
apply: (measure_null_subset hm _ hConull)=> z hz [v hv].
apply: hz; exists v.
have e : @euclidean_full_domain_point R n (set_val z) = z by apply: val_inj.
by rewrite e.
Qed.

(** Source for [current_tangent_locally_rectifiable_passage]:
    The locally rectifiable hypothesis of Federer 4.3.17 needs only compact
    ordinary germs, and the conclusion is the literal Hausdorff almost-
    everywhere local flat limit. This supports Federer 4.3.17(1), pp.
    457–458. *)
Theorem current_tangent_locally_rectifiable_passage (hm : (0 < m)%N)
    (T : C) (hT : Rep T) : LocalRect T ->
  (forall (Q : C) (hQ : Rep Q), Rect Q ->
    @current_has_original_tangent_limit_almost R h2 n m Q hQ) ->
  @current_has_original_tangent_limit_almost R h2 n m T hT.
Proof.
move=> hTR hCompact.
pose F := [set W : set IT | @open IT W /\
  exists Q : C, Rect Q /\ W `<=` ~` spt (T - Q)].
have hCov : (@setT IT) `<=` \bigcup_(W in F) W.
  move=> x _; have [Q [hQR hx]] := @hTR x Logic.I.
  pose W := ~` spt (T - Q).
  exists W; last exact hx.
  split.
  - apply: (inner_norm_openP (@euclidean_inner_productP R n) W).2.
    exact: closed_openC (@current_whole_support_closed R h2 n m hFull (T-Q)).
  by exists Q; split.
have [U hU] := euclidean_countable_open_base R n.
have [F' [hF' [hC hF]]]:=@countable_base_open_subcover IT U setT F hU
  (fun W hW => hW.1) hCov.
have hH := @hausdorff_measure_is_measure R IT m.
pose B := E T hT `\` Tangent T hT.
have hGamma := @current_open_ambient_variation_measure R h2 n m Full hFull T hT.
pose D := [set x : XT | exists v, partial_function_graph (O T hT)
  (@euclidean_full_domain_point R n x) v].
have hD : G T hT (~` D) = 0%E := current_tangent_original_orientation_ambient
  hT.
have hNull W : F' W -> H (W `&` B) = 0%E.
  move=> hW; have [_ [Q [hQR hQW]]] := hF' W hW.
  have hQ := current_finite_mass_representation
    (rectifiable_current_is_flat_finite_mass hQR).2.
  have hQE x : W x -> E T hT x <-> E Q hQ x.
    move=> hx; have [e _ _] := @current_tangent_germ_density_data R h2 n m
      T Q hT hQ x (hQW x hx).
    by rewrite /= e.
  pose A := W `&` E Q hQ `&` ~` D.
  have hA : H A = 0%E.
    have hG := @current_tangent_germ_variation R h2 n m hFull T Q hT hQ A
      (fun x hx => hQW x hx.1.1).
    have hB := @current_tangent_positive_density_dominated R h2 n m Q hQ hm
      hQR A (fun x hx => hx.1.2).
    rewrite hG in hB.
    have h0 := @measure_mono R XT (G T hT) hGamma A (~` D) (fun x hx => hx.2).
    rewrite hD in h0.
    apply/eqP; rewrite eq_le (measure_nonnegative hH) andbT.
    exact: le_trans hB h0.
  apply: (measure_null_subset hH _ (measure_null_union hH hA
    (hCompact Q hQ hQR)))=> x [hx [hE hBad]].
  have hEx := (hQE x hx).1 hE.
  case: (pselect (D x))=> [[v hv]|hNo]; last by left; split.
  right; split; first exact hEx.
  move=> hQT; apply: hBad.
  exact: (@current_tangent_pass_to_germ R h2 n m T Q hT hQ x
    (hQW x hx) v hv hQT).
apply: (measure_null_subset hH _ (measure_null_countable_union hH hC hNull)).
move=> x hx; have [W hW hxW] := hF x Logic.I.
by exists W; last split.
Qed.
End CurrentTangentLocalPassage.
