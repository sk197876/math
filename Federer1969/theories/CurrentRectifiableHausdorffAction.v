(** Federer (1969), 4.1.30, p. 388:
    identify the actual locally Lipschitz image
    with the original Hausdorff-density action. The
    scalar coarea identity and the actual
    current-image action determine the common real
    value. Every representative preserving the original
    partial eta gives the same current. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AlternatingForms AlternatingPairing
  CurrentSpaces CurrentDensityAction SmoothCompactSet LipschitzUP
  FlatCurrentsUP CurrentFlatLipschitzPushforwardSealed
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralUniqueness MeasureIntegralAlmostEquality HausdorffMeasure
  PartialFunctionUP PartialFunctionExtensionUP SummableRealFunctionUP
  CurrentRectifiableFieldUP CurrentRectifiableFieldLocus CurrentRectifiableSourceUP
  CurrentRectifiableSimpleDensityFlat CurrentRectifiableImageDensity
  CurrentRectifiableImageDensityDomain CurrentRectifiablePairedIntegrands
  CurrentRectifiableFiniteScalarIntegrals CurrentRectifiableLipschitzImageAction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section RectifiableHausdorffAction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n nu m:nat.
Local Notation X:=(R_n R n).
Local Notation Y:=(R_n R nu).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R nu)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R nu)).
Local Notation FullY:=(fun _:Y=>True).
Local Notation hY:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Local Notation H:=( @hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R nu)) m).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable K:smooth_compact_set hNX U.
Variable xi:X->exterior_power X m.
Variable T:@current_space R h2 n U hU m.
Hypothesis hXi:@is_current_rectifiable_field R h2 n m U K xi.
Hypothesis hT:@is_current_rectifiable_source R h2 n m U hU xi T.
Variable G:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) U G.
Local Notation hFlatT:=( @current_rectifiable_simple_density_flat R h2 n m
  U hU K xi T hXi hT).
Local Notation Q:=( @CurrentFlatLipschitzPushforward.value R h2 n nu m
  U FullY hU hY G (fun _ _=>Logic.I) hLocal T hFlatT).
Local Notation eta:=( @current_rectifiable_image_density R h2 n nu m
  (current_rectifiable_field_locus xi) G xi).

(** Source for [current_rectifiable_hausdorff_action]: the
    final actual current equality in 4.1.30,
    p. 388. No image-density action,
    extra integrability, normality, integer multiplicity or
    ambient Hausdorff Radon hypothesis is assumed. *)
Theorem current_rectifiable_hausdorff_action
    (w:Y->exterior_power Y m):
  is_partial_function_total_extension eta w->
  @is_current_density_action R h2 nu m H w Q.
Proof.
move=>hW phi.
have hAction:=@current_rectifiable_lipschitz_image_action
  R h2 n nu m U hU K xi T hXi hT G hLocal phi.
have[a [hSource hTarget]]:=@current_rectifiable_finite_scalar_integrals
  R h2 n nu m U hU K xi G phi hXi hLocal.
have hValue:a%:E=(@current_value R h2 nu FullY hY m Q phi)%:E:=
  measure_integral_unique hSource hAction.
rewrite hValue in hTarget.
apply:(measure_integral_almost_equal
  (@hausdorff_measure_is_measure R
    (inner_metric_space (@euclidean_inner_productP R nu)) m) hTarget).
have hDomain:=@current_rectifiable_image_density_conull_domain
  R h2 n nu m U hU K xi G hXi hLocal.
apply:(measure_almost_everywhere_mono
  (@hausdorff_measure_is_measure R
    (inner_metric_space (@euclidean_inner_productP R nu)) m) _ hDomain)
  =>y [v hEta].
exists (pairing v (@current_test_value R h2 nu FullY hY m phi y))%:E;split.
- apply/current_rectifiable_image_pairing_graph;exists v;by split.
- apply/real_total_integrand_graph;by rewrite (hW y v hEta).
Qed.
End RectifiableHausdorffAction.
