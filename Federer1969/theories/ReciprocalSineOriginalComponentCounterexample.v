(** Federer 4.1.31(2), pp. 389–390. A concrete connected class-one
    component and locally flat cycle meet the printed hypotheses. An
    orientation and the patchwise action exist, with nonzero local
    coefficient. The ordinary oriented Hausdorff integral does not
    give a current on the whole ambient plane. This last fact refutes
    that interpretation of the support formula on p. 389. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals
  constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanRealPlane MetricCartesianProductUP RealTrigonometrySealed HausdorffMeasure
  CurrentSpaces CurrentBoundary CurrentCoefficientNorms CurrentSupportExtensionality
  EuclideanCharacteristicCurrent FlatCurrentsUP EuclideanSubmanifoldUP
  EuclideanClosedSupportTubeNorm InnerOwnNormTopology SubmanifoldOrientationUP
  SubmanifoldOrientationCurrentUP SubmanifoldComponentConstancyUP SubmanifoldComponentLocalConstancy
  ReciprocalSineSubgraphCycle ReciprocalSineComponentLength ReciprocalSineComponentBoundarySupport
  ReciprocalSineComponentExtraneousSupport ReciprocalSineComponentChart OrientedHausdorffActionRequiresFiniteMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section Counterexample.
Variable R : realType.
Variable h2 : (1+1:R)!=0.
Local Notation X := (R_n R 2).
Local Notation NX := (inner_norm (@euclidean_inner_productP R 2)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R 2)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _:X=>True).
Local Notation hFull := (fun x (_:True)=>norm_full_domain_interior NX x).
Local Notation B := (@reciprocal_sine_component R).
Local Notation BT := [the topologicalType of set_type (B:set XT)].
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 2 1)).
Local Notation K := (@reciprocal_sine_component_box R).
Local Notation A := (@reciprocal_sine_subgraph R).
Local Notation TA := (@euclidean_characteristic_current R h2 2 A (@reciprocal_sine_subgraph_measurable R)).
Local Notation Gamma := (@current_boundary R h2 2 1 Full hFull TA).
Local Notation support := (@current_support R h2 2 Full hFull 1 Gamma).
Local Notation bd := (@current_boundary R h2 2 0 Full hFull Gamma).
Local Notation Action := (@is_submanifold_orientation_current R h2 2 1 Full hFull B).
Local Notation Orient := (@is_submanifold_orienting_field R h2 2 1 B).
Local Notation Germ := (@is_submanifold_oriented_current_germ R h2 2 1 Full hFull B).

(** Source for [reciprocal_sine_component_undefined_test_integral]:
    the scope of the ambient comparison in Federer 4.1.31(2), p. 389.
    On the connected oscillating graph, every orientation admits a
    smooth compact test whose ordinary oriented integral has no finite
    value. The coordinate-test bound and the infinite length in the
    compact box suffice. *)
Theorem reciprocal_sine_component_undefined_test_integral (eta : BT -> VT) :
  Orient eta ->
  exists phi : @current_test_space R h2 2 Full hFull 1,
    ~ exists a : R, @is_submanifold_oriented_integral R h2 2 1 Full hFull B eta phi a.
Proof.
move=> hEta; apply: contrapT => hNoTest.
have hTests (phi : @current_test_space R h2 2 Full hFull 1) :
    exists a : R, @is_submanifold_oriented_integral R h2 2 1 Full hFull B eta phi a.
  apply: contrapT => hNoValue; apply: hNoTest; by exists phi.
have hCompact := (@inner_norm_compact_topology_iff R X (@euclidean_inner_product R 2)
  (@euclidean_inner_productP R 2) K).1 (@reciprocal_sine_component_box_compact R).1.
have hFinite := @oriented_hausdorff_test_integrals_require_local_finiteness R h2 2 1
  Full B hFull eta (submanifold_orienting_unit hEta) hTests K hCompact (fun _ _=>Logic.I).
by rewrite inner_own_norm_hausdorff setIC (@reciprocal_sine_component_box_length R) ltxx in hFinite.
Qed.

(** Source for [reciprocal_sine_original_component_counterexample]:
    all premises of 4.1.31(2), p. 389, hold on the entire plane. The
    cycle is the actual boundary of the bounded measurable subgraph.
    Part (2)'s local constancy proof on pp. 389–390 supplies an
    orientation and its nonzero coefficient independently of the
    asserted interpretation by a global integral. *)
Theorem reciprocal_sine_original_component_counterexample :
  @is_euclidean_submanifold R 2 1 1 B /\ @connected XT B /\
  @is_locally_flat_current R h2 2 1 Full hFull Gamma /\
  @closed (subspace (Full : set XT)) (support `\` B) /\ bd=0 /\
  (exists a:X, B a /\ @connected_component XT B a=B /\ support a) /\
  (exists r:R, exists zeta:BT->VT, 0<r /\ Orient zeta /\ Germ zeta Gamma r) /\
  forall eta:BT->VT, Orient eta -> ~exists T:@current_space R h2 2 Full hFull 1, Action eta T.
Proof.
have [hMan hConn] := @reciprocal_sine_connected_submanifold R.
have [hExtra [hLocal hCycle]] := @reciprocal_sine_extraneous_support_closed R h2.
have hRel : @closed (subspace (Full:set XT)) (support `\` B).
  apply: (@closed_subspaceP XT Full (support `\` B)).2.
  exists (support `\` B); [exact hExtra|reflexivity].
have hBoundary : @current_support R h2 2 Full hFull 0 bd `<=` Full `\` B.
  move=>z hz; rewrite hCycle in hz.
  exact: False_ind _ ((@current_empty_support_iff_zero R h2 2 0 Full hFull 0).2 (erefl _) z hz).
pose s := (1/2:R).
pose a := @euclidean_real_plane_pair R s (@RealTrigonometry.sine R s^-1).
have ha : B a.
  change ((0<euclidean_real_plane_first a<1) /\
    euclidean_real_plane_second a=@RealTrigonometry.sine R ((euclidean_real_plane_first a)^-1)).
  rewrite /a (metric_product_first_pair (@euclidean_real_plane_is_metric_product R))
    (metric_product_second_pair (@euclidean_real_plane_is_metric_product R)).
  split; last by []; apply/andP; split.
  - by rewrite /s divr_gt0 // ltr0n.
  - by rewrite /s ltr_pdivrMr // mul1r ltr1n.
have hC : @connected_component XT B a=B.
  apply/seteqP; split; first exact: (@connected_component_sub XT B a).
  exact: (@connected_component_max XT B B a ha (fun z hz=>hz) hConn).
have hSupport := @reciprocal_sine_graph_boundary_support R h2 a ha.
have hMeet : exists z:X, @connected_component XT B a z /\ support z.
  exists a; by rewrite hC.
have hPatch := @submanifold_component_positive_constancy R h2 2 0 Full hFull B
  (fun _ _=>Logic.I) hMan a Gamma hLocal hRel hBoundary hMeet.
rewrite hC in hPatch.
have [r [zeta [hr [hOrient [_ hGerm]]]]] := hPatch.
split; first exact hMan; split; first exact hConn; split; first exact hLocal.
split; first exact hRel; split; first exact hCycle.
split; first by exists a; split; [exact ha|split].
split; first by exists r,zeta; split; [exact hr|split].
move=> eta hEta [T hT].
have [phi hNoValue] := reciprocal_sine_component_undefined_test_integral hEta.
apply: hNoValue; exists (@current_value R h2 2 Full hFull 1 T phi).
exact: hT phi.
Qed.
End Counterexample.
