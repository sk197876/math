(** Federer (1969), 4.3.14, p. 453: the actual variation of a
    locally rectifiable current has positive density almost everywhere,
    and its tangent plane is the plane of the actual orientation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric InnerNormTopologyAdapters HilbertFormCompactness ExteriorGrading
  ModuleQuotient AssociatedSubspace EuclideanLebesgueHaar CountableBaseLindelof CurrentSpaces
  CurrentDomain CurrentSupportGeometry CurrentWholeSupportClosed
  CurrentIntegrationCriterion CurrentFiniteMassRepresentation
  CurrentOrientationSealed CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws EuclideanFullDomainMeasure NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  AdmissibleDeformationRectifiableRestriction
  RectifiableCurrentCharacterisationUP RectifiableCurrentCharacterisation
  MeasureUP MeasureBasic MeasurePushforward MeasureAlmostUP MeasureAlmostBasic
  MetricDensities PartialFunctionUP MeasureApproximateTangentUP
  CurrentTangentLocalPassage CurrentTangentLocalMass CurrentTangentDataGerm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeTangentData.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation V := (exterior_power X m).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation U := (@setT X).
Local Notation hU := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X N x).
Local Notation UD := (current_domain R n U).
Local Notation C := (@current_space R h2 n U hU m).
Local Notation spt := (@current_support R h2 n U hU m).
Local Notation Rep := (@is_integration_representable_current R h2 n m U hU).
Local Notation Rect := (@is_rectifiable_current R h2 n U hU m).
Local Notation G T hT := (@CurrentOpenAmbientVariation.value R h2 n m U hU T hT).
Local Notation O T hT := (@CurrentOrientation.value R h2 n m U hU T hT).
Local Notation pt x := (@euclidean_full_domain_point R n x).
Local Definition cone_tangent_data_at (T : C) (hT : Rep T) (x : X) (v : V) (q : nat) :=
  (0 < q)%N /\ partial_function_graph (O T hT) (pt x) v /\
  partial_function_graph (@metric_density R XT m (G T hT)) x (q%:R)%:E /\
  measure_approximate_tangent_cone hN (G T hT) m x =
    [set z | FedererSimple.T v z].
Local Notation At := (@cone_tangent_data_at).

(** Federer (1969), 4.1.28(1),(5), p. 385, and 4.1.7, p. 357.
    The full-domain measure is the actual pushforward from the
    open-domain subtype, so the two almost-everywhere laws agree. *)
Lemma current_cone_rectifiable_tangent_data (T : C) (hT : Rep T) :
  (0 < m)%N -> Rect T ->
  measure_almost_everywhere (G T hT) [set x : XT |
    exists (v : V) (q : nat), At T hT x v q].
Proof.
move=> hm hR.
have hC := rectifiable_current_compact_support hR.
have hEq := @federer_4_1_28 R h2 n m U hU T hC hm.
have [_ [hT' [_ hAt]]] := hEq.2.2.2.1 hR.
have eProof : hT' = hT := Prop_irrelevance _ _.
subst hT'.
rewrite /measure_almost_everywhere {1}current_open_ambient_variation_actual
  /measure_pushforward.
have hMu := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU T hT)).
apply: (measure_null_subset hMu _ hAt)=> x hx.
move=> [v [q [hv [_ [hq [hD hTan]]]]]].
apply: hx; exists v,q; split; first exact hq.
change (partial_function_graph (O T hT) (pt (set_val x)) v /\
  partial_function_graph (@metric_density R XT m (G T hT)) (set_val x) (q%:R)%:E /\
  measure_approximate_tangent_cone hN (G T hT) m (set_val x) =
    [set z | FedererSimple.T v z]).
have ex : pt (set_val x) = x by apply: val_inj.
by rewrite ex; exact: (conj hv (conj hD hTan)).
Qed.

(** Federer (1969), 4.3.14, p. 453, applies the local consequence of
    4.1.28, p. 385. On each open agreement germ both measures and the
    positive density and oriented tangent data coincide. *)
Lemma current_cone_locally_rectifiable_tangent_data (T : C) (hT : Rep T) :
  (0 < m)%N -> @is_locally_rectifiable_current R h2 n U hU m T ->
  measure_almost_everywhere (G T hT) [set x : XT |
    exists (v : V) (q : nat), At T hT x v q].
Proof.
move=> hm hR.
pose F := [set W : set IT | @open IT W /\
  exists Q : C, Rect Q /\ W `<=` ~` spt (T - Q)].
have hCov : (@setT IT) `<=` \bigcup_(W in F) W.
  move=> x _; have [Q [hQR hx]] := @hR x Logic.I.
  pose W := ~` spt (T - Q).
  exists W; last exact hx.
  split; last by exists Q; split.
  apply: (inner_norm_openP (@euclidean_inner_productP R n) W).2.
  exact: closed_openC (@current_whole_support_closed R h2 n m hU (T-Q)).
have [B hB] := euclidean_countable_open_base R n.
have [F' [hF' [hCount hCover]]] := @countable_base_open_subcover IT B setT F hB
  (fun W hW => hW.1) hCov.
have hG := @current_open_ambient_variation_measure R h2 n m U hU T hT.
pose P := [set x : XT | exists (v : V) (q : nat), At T hT x v q].
have hOrient := @current_tangent_original_orientation_ambient R h2 n m T hT.
pose D := [set x : XT | exists v, partial_function_graph (O T hT) (pt x) v].
have hD : G T hT (~` D) = 0%E := hOrient.
have hNull W : F' W -> G T hT (W `&` ~` P) = 0%E.
  move=> hW; have [_ [Q [hQR hQW]]] := hF' W hW.
  have hQ := current_finite_mass_representation
    (rectifiable_current_is_flat_finite_mass hQR).2.
  have hAtQ := @current_cone_rectifiable_tangent_data Q hQ hm hQR.
  have hMQ := @current_open_ambient_variation_measure R h2 n m U hU Q hQ.
  pose PQ := [set x : XT | exists (v : V) (q : nat), At Q hQ x v q].
  have hBadQ : G T hT (W `&` ~` PQ) = 0%E.
    rewrite -(@current_tangent_germ_variation R h2 n m hU T Q hT hQ
      (W `&` ~` PQ) (fun x hx => hQW x hx.1)).
    exact: (@measure_null_subset R XT (G Q hQ) hMQ (W `&` ~` PQ)
      (~` PQ) (fun _ hx => hx.2) hAtQ).
  apply: (measure_null_subset hG _ (measure_null_union hG hD hBadQ)).
  move=> x [hx hPx]; case: (pselect (D x))=> [[v hv]|hNo]; last exact: or_introl hNo.
  right; split=> //; move=> [w [q [hq [hw [hQd hTan]]]]].
  have [hUp hLow hCon] := @current_tangent_germ_density_data R h2 n m
    T Q hT hQ x (hQW x hx).
  have hTd : partial_function_graph (@metric_density R XT m (G T hT)) x (q%:R)%:E.
    apply/metric_density_graph; by rewrite hUp hLow; apply/metric_density_graph.
  have hWeight := @current_tangent_germ_weighted_orientation R h2 n m
    T Q hT hQ x (hQW x hx) (q%:R) v w hTd hQd hv hw.
  have hqR : (0 < (q%:R : R)) by rewrite ltr0n.
  have evw : v = w := scalerI (lt0r_neq0 hqR) hWeight.
  apply: hPx; exists v,q; split=> //; split=> //; split=> //.
  by rewrite hCon hTan evw.
apply: (measure_null_subset hG _ (measure_null_countable_union hG hCount hNull)).
move=> x hx; have [W hW hxW] := hCover x Logic.I.
by exists W; last split.
Qed.
End CurrentConeTangentData.
