(** Federer (1969), 4.3.11, p. 449: identify the pointwise
    mass density and orientation of the original current from
    its local oriented chart. The variation and orientation
    are those of 4.1.7, pp. 357–358. Use the local orientation
    of 4.1.31, p. 390, and variation scaling in 4.2.29, p. 435. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm ExteriorGrading
  EuclideanSubmanifoldUP SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationNormalized SubmanifoldPositiveOriginalOrientation
  CurrentSpaces CurrentDomain CurrentCoefficientNorms CurrentIntegrationCriterion CurrentOrientationSealed
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws NormalisedCurrentSealed
  CurrentOpenRestriction CurrentLocalOpenTraceRepresentation CurrentOriginalOrientationOpenLocality
  CurrentOpenRestrictionVariation CurrentScaledVariationAndOrientation
  OpenSubtypeTraceMeasure MetricDensities AdmissibleDeformationRectifiableLocal CurrentTangentDensityScale
  HausdorffMeasure MeasureUP MeasureBasic MeasureRestriction MeasurePushforward MeasureScaleIntegral
  PartialFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OriginalDensity.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N m : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation V := (real_norm_metric_space (@current_vector_mass_real_norm R h2 N m)).
Local Notation H := (@hausdorff_measure R XT m).
Variables (U W : set XT).
Hypotheses (hU : forall x,U x -> norm_domain_interior NX U x)
  (hW : forall x,W x -> norm_domain_interior NX W x) (hWU : forall x,W x -> U x)
  (hOpen : open W).
Local Notation UT := (current_domain R N U).
Local Notation WT := (current_domain R N W).
Local Notation C U hU := (@current_space R h2 N U hU m).
Local Notation G U hU T hT := (@CurrentOpenAmbientVariation.value R h2 N m U hU T hT).
Local Notation mu U hU T hT := (@NormalisedCurrent.measure R h2 N m U hU T hT).
Local Notation Rep U hU := (@is_integration_representable_current R h2 N m U hU).
Variable (T : C U hU) (hT : Rep U hU T).
Local Notation S := (@current_open_restriction R h2 N m W U hW hU hWU T).
Local Notation hS := (@current_local_open_restriction_representable R h2 N m W U hW hU hWU T hT).
Variable B : set XT.
Local Notation BT := (set_type B).
Variables (eta : BT->V) (P : C W hW) (hP : Rep W hW P).
Hypotheses (hBW : B `<=` W) (hB : @is_euclidean_submanifold R N m 1%N B)
  (hEta : @is_submanifold_orienting_field R h2 N m B eta)
  (hPAction : @is_submanifold_orientation_current R h2 N m W hW B eta P)
  (hFinite : (H B< +oo)%E).
Variables (b : BT) (c : R).
Hypotheses (hc : 0<c) (hModel : S=c*:P).
Local Notation x := (set_val b).
Local Notation bW := (@open_subtype_inclusion XT B W hBW b).
Local Notation bU := (@current_open_domain_inclusion R N W U hWU bW).
Local Notation H0 := (measure_restrict H B).

(** Source for [slice_transverse_original_density]: in
    Federer 4.3.11, p. 449, the ordinary density and
    pointwise original orientation are those of the
    signed local manifold model. *)
Theorem slice_transverse_original_density :
  partial_function_graph (@metric_density R XT m H0) x 1%E ->
  partial_function_graph (@metric_density R XT m (G U hU T hT)) x c%:E /\
  partial_function_graph (@CurrentOrientation.value R h2 N m U hU T hT) bU (eta b).
Proof.
move=> hMd.
have hGraph := @submanifold_positive_original_orientation_at_point R h2 N m W hW B hBW hB hFinite
  eta hEta P hPAction c hc S hS hModel b bW (erefl _).
have hOrth := @current_original_orientation_open_locality R h2 N m W U hW hU hWU T hT hS
  bW (eta b) hGraph.
split; last exact: hOrth.
have hFiniteLocal (K : set XT) (_ : compact K) (_ : K `<=` W) : (H (B `&` K)< +oo)%E.
  have hBK : B `&` K `<=` B by move=> y hy; exact: hy.1.
  exact: (le_lt_trans (@measure_mono R XT H (@hausdorff_measure_is_measure R XT m) _ _ hBK) hFinite).
have [hGP _] := @submanifold_orientation_current_normalized R h2 N m W hW B eta P hPAction
  hBW hB hFiniteLocal hEta hP.
pose hPred (Z : C W hW) := forall (hZ : Rep W hW Z), G W hW Z hZ=measure_scale c H0.
have hPscale : hPred (c*:P).
  move=> hScale.
  have e := @current_scaled_variation R h2 N m W hW P hP c hScale.
  rewrite (@current_open_ambient_variation_actual R h2 N m W hW (c*:P) hScale)
    e (ger0_norm (ltW hc)) -hGP
    (@current_open_ambient_variation_actual R h2 N m W hW P hP).
  by apply: funext=> E; rewrite /measure_pushforward /measure_scale.
have eS := (eq_ind_r hPred hPscale hModel hS).
have eG : G W hW S hS=measure_restrict (G U hU T hT) W.
  rewrite (@current_open_ambient_variation_actual R h2 N m W hW S hS)
    (@current_local_open_restriction_variation R h2 N m W U hW hU hWU T hT hS).
  have hTrace := @open_subtype_trace_pushforward R XT W U hWU (mu U hU T hT).
  rewrite (@current_open_ambient_variation_actual R h2 N m U hU T hT).
  apply: funext=> E.
  have e := congr1 (fun F=>F (set_val @^-1` E)) hTrace.
  rewrite /measure_pushforward /measure_restrict in e *.
  exact: e.
have hMass : partial_function_graph
    (@metric_density R XT m (measure_restrict (G U hU T hT) W)) x c%:E.
  rewrite -eG eS.
  have h := @current_tangent_metric_density_scale R XT m H0 x c 1%E hc hMd.
  by rewrite mule1 in h.
have hxW : W x := @hBW x (set_valP b).
exact: ((@metric_density_open_restrict_graph R XT m (G U hU T hT) W x c%:E hOpen hxW).1 hMass).
Qed.
End OriginalDensity.
