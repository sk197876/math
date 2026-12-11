(** Federer (1969), 4.1.30, pp. 387–388:
    the action integral uses the unnormalised
    exterior differential Lambda_m ap Dg applied
    to xi. Unlike the normalized fibre
    summand, this graph keeps critical points
    where the exterior image is zero. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness ExteriorGrading
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction
  MeasureUP MeasureRestriction HausdorffMeasure MeasureApproximateDifferentialUP
  PartialExteriorMapUP PartialExteriorMapSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_differential_image_relation]: the
    coefficient in the original action integral,
    4.1.30, pp. 387–388. The actual partial
    approximate derivative, including critical values, acts
    only where xi is in its exterior domain. *)
Definition current_rectifiable_differential_image_relation (R:realType) n nu m
    (W:set (R_n R n)) (G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m) x
    (v:exterior_power (R_n R nu) m):Prop:=
  (~W x /\ v=0) \/
  exists (d:partial_function (R_n R n) (R_n R nu))
    (hLinear:has_partial_linear_representative d),
    W x /\
    is_measure_approximate_differential (inner_norm (@euclidean_inner_productP R nu))
      (inner_norm_real_norm (@euclidean_inner_productP R n))
      (measure_restrict (@hausdorff_measure R
        (inner_metric_space (@euclidean_inner_productP R n)) m) W) m
      (partial_function_source_restrict W (partial_function_total G)) x d /\
    partial_function_graph (@PartialExteriorMaps.value R (R_n R n) (R_n R nu)
      m d hLinear) (xi x) v.

(** Source for [is_current_rectifiable_differential_image]: the
    literal unnormalised partial coefficient graph
    of 4.1.30, pp. 387–388, independently
    specified before existence and opaque selection. *)
Definition is_current_rectifiable_differential_image (R:realType) n nu m
    (W:set (R_n R n)) (G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (a:partial_function (R_n R n) (exterior_power (R_n R nu) m)):Prop:=
  forall x v,partial_function_graph a x v<->
    @current_rectifiable_differential_image_relation R n nu m W G xi x v.
