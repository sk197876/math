(** Federer (1969), 4.1.30, p. 388:
    the actual Lipschitz image equals the
    actual Hausdorff-density current. Its local density
    inputs follow from the original image-field L1
    conclusion. Opaque current values are compared
    by the preceding independent action specification. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading CurrentSpaces SmoothCompactSet
  CurrentDensityUP CurrentDensitySealed CurrentDensityUniqueness
  CurrentSummableDensityLocal CurrentLipschitzHausdorffDensity
  LipschitzUP FlatCurrentsUP CurrentFlatLipschitzPushforwardSealed
  MeasureUP HausdorffMeasure PartialFunctionUP PartialFunctionExtensionUP
  CurrentRectifiableFieldUP CurrentRectifiableFieldLocus CurrentRectifiableSourceUP
  CurrentRectifiableSimpleDensityFlat CurrentRectifiableImageDensity
  CurrentRectifiableImageMeasurable CurrentRectifiableImageSummable
  CurrentRectifiableHausdorffAction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section RectifiableHausdorffDensity.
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
Local Notation hH:=( @hausdorff_measure_is_measure R
  (inner_metric_space (@euclidean_inner_productP R nu)) m).
Local Notation hBorel:=( @current_area_hausdorff_measure_open_measurable R nu m).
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

(** Source for [current_rectifiable_hausdorff_density]: the
    final equality of the original image
    and Hausdorff-density currents in 4.1.30,
    p. 388. Both sides are
    actual opaque current values. All auxiliary
    density-construction evidence is derived inside the
    theorem from the original field and map. *)
Theorem current_rectifiable_hausdorff_density
    (w:Y->exterior_power Y m):
  is_partial_function_total_extension eta w->
  exists hField:@is_locally_integrable_current_density R h2 nu m H w,
    Q=@CurrentDensity.value R h2 nu m H hH hBorel w hField.
Proof.
move=>hW.
have[a [hIntegral _]]:=@current_rectifiable_image_representative_lone
  R h2 n nu m U hU K xi G hXi hLocal w hW.
have hMeas:=@current_rectifiable_image_representative_measurable
  R h2 n nu m U hU K xi G hXi hLocal w hW.
have hField:=@current_summable_density_locally_integrable R h2 nu m
  H hH hBorel w a hMeas hIntegral.
exists hField.
exact:(@current_density_action_unique R h2 nu m H w Q
  (@CurrentDensity.value R h2 nu m H hH hBorel w hField)
  (@current_rectifiable_hausdorff_action R h2 n nu m
    U hU K xi T hXi hT G hLocal w hW)
  (@CurrentDensity.laws R h2 nu m H hH hBorel w hField)).
Qed.
End RectifiableHausdorffDensity.
