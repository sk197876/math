(** Federer (1969), 4.1.31, p. 391:
    identify a compact image current
    through its original Hausdorff density.
    The preceding 4.1.30 action is
    invariant under actual almost equality;
    no exceptional approximate differential is
    assigned an artificial graph value. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing CurrentSpaces CurrentDensityAction
  SmoothCompactSet LipschitzUP FlatCurrentsUP CurrentFlatLipschitzPushforwardSealed
  HausdorffMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralAlmostEquality PartialFunctionUP PartialFunctionExtensionUP
  PartialFunctionExtensionSealed SummableRealFunctionUP
  CurrentRectifiableFieldUP CurrentRectifiableFieldLocus CurrentRectifiableSourceUP
  CurrentRectifiableSimpleDensityFlat CurrentRectifiableImageDensity
  CurrentRectifiableHausdorffAction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ImageAlmostAction.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n nu m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R nu).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R nu)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R nu)).
Local Notation Full := (fun _ : Y => True).
Local Notation hFull := (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation H := (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m).
Variable U : set X.
Hypothesis hU : forall x,U x->norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Variable xi : X -> exterior_power X m.
Variable T : @current_space R h2 n U hU m.
Hypothesis hXi : @is_current_rectifiable_field R h2 n m U K xi.
Hypothesis hT : @is_current_rectifiable_source R h2 n m U hU xi T.
Variable G : X -> Y.
Hypothesis hLocal : @is_locally_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) U G.
Local Notation FlatT := (@current_rectifiable_simple_density_flat R h2 n m U hU K xi T hXi hT).
Local Notation Q := (@CurrentFlatLipschitzPushforward.value R h2 n nu m U Full hU hFull
  G (fun _ _=>Logic.I) hLocal T FlatT).
Local Notation eta := (@current_rectifiable_image_density R h2 n nu m
  (current_rectifiable_field_locus xi) G xi).

(** Source for [current_rectifiable_image_almost_action]:
    the actual Hausdorff action used
    to identify the diffeomorphism image
    in 4.1.31, p. 391.
    A proved almost graph agreement
    suffices; the earlier action supplies
    integrability and its actual real value. *)
Theorem current_rectifiable_image_almost_action
    (w : Y -> exterior_power Y m) :
  measure_almost_everywhere H [set y | exists v,
    partial_function_graph eta y v /\ w y=v] ->
  @is_current_density_action R h2 nu m H w Q.
Proof.
move=> hW.
pose r := @PartialFunctionExtension.value Y (exterior_power Y m) eta 0%R.
pose hR := @PartialFunctionExtension.laws Y (exterior_power Y m) eta 0%R.
have hAction := @current_rectifiable_hausdorff_action R h2 n nu m U hU K xi T hXi hT
  G hLocal r hR.
move=> phi.
apply: (measure_integral_almost_equal
  (@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m)
  (hAction phi)).
apply: (measure_almost_everywhere_mono
  (@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m)
  _ hW)=> y [v [hEta hValue]].
exists (pairing v (@current_test_value R h2 nu Full hFull m phi y))%:E; split;
  apply/real_total_integrand_graph.
- exact (congr1 (fun z : exterior_power Y m =>
    (pairing z (@current_test_value R h2 nu Full hFull m phi y))%:E) (hR y v hEta)).
- exact (congr1 (fun z : exterior_power Y m =>
    (pairing z (@current_test_value R h2 nu Full hFull m phi y))%:E) hValue).
Qed.
End ImageAlmostAction.
