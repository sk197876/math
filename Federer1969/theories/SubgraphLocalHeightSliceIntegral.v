(** Federer (1969), 4.5.9 (13), p. 489. The signed test integral of
    local height slices is obtained by applying 4.3.2(1), p. 438, on
    a compact cutoff germ containing the test support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AlternatingZero
  SmoothTestSpaces SmoothTestEvaluation CurrentSpaces CurrentPointEvaluation
  CurrentSupportGeometry CurrentContraction CurrentContractionSupport
  CurrentTestFormProduct CurrentDegreeTransport CurrentDegreeTransportSupport
  SmoothFormPullbackSealed SmoothCompactSet CurrentScalarCutoffs
  LipschitzUP FlatCurrentsUP FlatCurrentUnion MapSliceLocalFlat
  MapSliceDefinition MapSliceCurrent MapSliceBallForm MapSliceSmoothContraction
  SlicePropertiesIntegral EuclideanLebesgueDimensions MeasureAlmostUP
  MeasureAlmostBasic MeasureIntegralUP SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphLocalHeightSliceIntegral.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N q k : nat.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R q).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R q)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY :=
  (inner_norm_real_norm (@euclidean_inner_productP R q)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Arguments hU : clear implicits.
Variable f : X -> Y.
Hypothesis hLocal : @is_locally_metric_lipschitz R XT YT U f.
Local Notation Full := (fun _ : Y => True).
Local Notation hFull := (fun (y : Y) (_ : True) =>
  norm_full_domain_interior NY y).
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation D d := (@current_test_space R h2 N U hU d).
Local Notation DY := (@current_test_space R h2 q Full hFull q).
Local Notation cv d := (@current_value R h2 N U hU d).
Local Notation tvY := (@current_test_value R h2 q Full hFull q).
Local Notation supp d := (@current_test_support R h2 N d U hU).
Local Notation hE d := (@current_smooth_space_laws R h2 N U hU d).
Local Notation hEY := (@current_smooth_space_laws R h2 q Full hFull q).
Local Notation inc d := (smooth_test_inclusion (hE d)).
Local Notation lflat d := (@is_locally_flat_current R h2 N d U hU).
Local Notation contract k d psi T :=
  (@current_contraction R h2 N k d U hU (inc k psi) T).
Local Notation slice T hT y :=
  (@map_slice R h2 N q k U hU f hLocal T hT y).
Local Notation local_slice T hT y :=
  (@map_slice_local R h2 N q k U hU f hLocal T hT y).
Local Notation Leb := (@euclidean_lebesgue_measure R q).
Local Notation Omega := (@map_slice_volume_form R h2 q).
Local Notation weighted := (@slice_scalar_volume_form R h2 q).
Local Notation transport := (@current_degree_transport R h2 N U hU
  (k + q) (q + k) (addnC k q)).
Local Notation pull hf := (@SmoothFormPullback.operator R h2 N q q U
  Full hU hFull f (fun _ _ => I) hf).
Local Notation classical hf phi T := (@current_contraction R h2 N q k U hU
  (pull hf (smooth_test_inclusion hEY phi)) (transport T)).

(** Source for [subgraph_local_slice_compact_test_integral]: the local
    definition of the slice in 4.3.1, p. 437, gives the same signed
    action on a compact test as a flat scalar cutoff of the input
    current for 4.3.2(1), p. 438. Used in 4.5.9 (13), p. 489. *)
Theorem subgraph_local_slice_compact_test_integral (T : C (k + q))
    (hT : lflat (k + q) T) (psi : D k) (Phi : Y -> R)
    (gamma : D 0%N) (V : set X) :
  (forall x, V x -> @current_test_value R h2 N U hU 0%N gamma x =
    @zero_form R X R^o 1) -> supp k psi `<=` V ->
  is_slice_bounded_baire_function Phi ->
  is_measure_integral Leb (real_total_integrand
    (fun y => Phi y * cv k (local_slice T hT y) psi))
    (cv k (@map_slice_form_contraction R h2 N q k U hU f hLocal
      (contract 0%N (k + q) gamma T) (hT gamma) (weighted Phi)) psi)%:E.
Proof.
move=> hOne hPsi hPhi.
have hI := @federer_4_3_2_1 R h2 N q k U hU f hLocal
  (contract 0%N (k + q) gamma T) (hT gamma) Phi psi hPhi.
have hLeb := euclidean_lebesgue_is_measure R q.
apply: (slice_real_total_almost_integral hLeb _ hI).
have hAE := @federer_4_3_1_slice_locally_flat R h2 N q k U hU
  f hLocal T hT.
apply: (measure_almost_everywhere_mono hLeb _ hAE) => y [hZ _] /=.
have hEq := map_slice_at_eq (hZ gamma).
by rewrite hEq current_contraction_evaluation
  (map_slice_cutoff_test_fix hOne hPsi).
Qed.

(** Source for [subgraph_local_slice_smooth_test_integral]: for smooth
    f the right side of the signed test integral in 4.3.2(1), p. 438,
    is the ordinary contraction by the smooth pullback, by 4.3.1,
    p. 435. The local case for ambient compact tests is used in 4.5.9
    (13), p. 489. The target volume form has a compact smooth weight. *)
Theorem subgraph_local_slice_smooth_test_integral
    (hf : norm_class_all_orders hNX hNY U f) (T : C (k + q))
    (hT : lflat (k + q) T) (psi : D k) (Phi : Y -> R) (phi : DY) :
  is_slice_bounded_baire_function Phi -> tvY phi = weighted Phi ->
  is_measure_integral Leb (real_total_integrand
    (fun y => Phi y * cv k (local_slice T hT y) psi))
    (cv k (classical hf phi T) psi)%:E.
Proof.
move=> hPhi hVolume.
have [K hK] := smooth_test_support_bound (hE k) psi.
have [gamma [V [_ [hKV [_ hOne]]]]] :=
  @current_compact_scalar_cutoff R h2 N U hU K.
have hPsi : supp k psi `<=` V := subset_trans hK hKV.
have hI := subgraph_local_slice_compact_test_integral hT hOne hPsi hPhi.
rewrite -hVolume (@federer_4_3_1_smooth_contraction R h2 N q k U hU f
  hLocal hf) in hI.
have hAction : cv k (classical hf phi (contract 0%N (k + q) gamma T)) psi =
    cv k (classical hf phi T) psi.
  rewrite !current_contraction_evaluation !current_degree_transport_evaluation
    current_contraction_evaluation.
  have hSub : supp (k + q)
      (@current_test_degree_transport R h2 N U hU (q + k) (k + q)
        (esym (addnC k q)) (@current_test_form_product R h2 N q k U hU
          (pull hf (smooth_test_inclusion hEY phi)) psi)) `<=` V.
    rewrite current_test_degree_transport_support.
    apply: subset_trans _ hPsi.
    exact: current_test_form_product_support_subset.
  by rewrite (map_slice_cutoff_test_fix hOne hSub).
by rewrite hAction in hI.
Qed.
End SubgraphLocalHeightSliceIntegral.
