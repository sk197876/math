(** Federer (1969), 4.1.30, pp. 387–388:
    the original summand is Lambda_m ap Dg
    applied to xi, divided by ap J_m g.
    Retain the actual approximate differential on its
    tangent domain. Outside W the coefficient is
    zero; critical and exceptional points inside W
    are not assigned arbitrary differential values. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness ExteriorGrading
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction
  MeasureUP MeasureRestriction HausdorffMeasure
  MeasureApproximateDifferentialUP PartialExteriorNormUP
  PartialExteriorMapUP PartialExteriorMapSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RectifiableNormalisedImageUP.
Variable R:realType.
Variables n nu m:nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R nu).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R nu)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation H := (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m).
Variable W:set X.
Variable G:X->Y.
Variable xi:X->exterior_power X m.
Local Notation g := (partial_function_source_restrict W (partial_function_total G)).
Local Notation mu := (measure_restrict H W).

(** Source for [current_rectifiable_normalised_image_relation]: the
    exact intrinsic summand in 4.1.30, p. 388.
    The exterior graph depends only on tangent
    values. Its model-existence proof selects no ambient map. *)
Definition current_rectifiable_normalised_image_relation x
    (v:exterior_power Y m):Prop:=
  (~W x /\ v=0) \/
  exists (d:partial_function X Y) (hLinear:has_partial_linear_representative d),
  exists j:R,exists z:exterior_power Y m,
    W x /\ is_measure_approximate_differential NY hNX mu m g x d /\
    is_partial_exterior_norm m d j /\ j!=0 /\
    partial_function_graph (@PartialExteriorMaps.value R X Y m d hLinear) (xi x) z /\
    v=j^-1*:z.

(** Source for [is_current_rectifiable_normalised_image]: the original
    partial summand graph for the full fibre
    sum in 4.1.30, p. 388. Undefined
    approximate differential points remain outside the graph. *)
Definition is_current_rectifiable_normalised_image
    (u:partial_function X (exterior_power Y m)):Prop:=
  forall x v,partial_function_graph u x v<->
    current_rectifiable_normalised_image_relation x v.
End RectifiableNormalisedImageUP.
