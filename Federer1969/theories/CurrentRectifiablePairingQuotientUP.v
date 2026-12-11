(** Federer (1969), 4.1.30, p. 388:
    the scalar auxiliary for the preceding weighted
    coarea formula pairs the intrinsic exterior image
    with a target form and divides by
    the intrinsic Jacobian. Its scalar value is
    zero at zero Jacobian; the original normalized
    vector summand retains its nonzero-Jacobian domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness ExteriorGrading AlternatingForms AlternatingPairing
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction PartialFunctionExtensionality
  MeasureUP MeasureRestriction HausdorffMeasure MeasureApproximateDifferentialUP
  PartialExteriorNormUP PartialExteriorMapUP PartialExteriorMapSealed ExtendedRealOrderTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_pairing_quotient_relation]: the
    original scalar coarea auxiliary in the proof
    of 4.1.30, p. 388, specified
    independently of a representative or graph construction.
    Its target coefficient field is arbitrary; actual
    test forms are supplied in the current-action theorem. *)
Definition current_rectifiable_pairing_quotient_relation (R:realType) n nu m
    (W:set (R_n R n)) (G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (k:R_n R nu->A_m (R_n R nu) R^o m) x (t:extended_real_line R):Prop:=
  (~W x /\ t=0%E) \/
  exists (d:partial_function (R_n R n) (R_n R nu))
    (hLinear:has_partial_linear_representative d) (j:R)
    (z:exterior_power (R_n R nu) m),
    W x /\
    is_measure_approximate_differential (inner_norm (@euclidean_inner_productP R nu))
      (inner_norm_real_norm (@euclidean_inner_productP R n))
      (measure_restrict (@hausdorff_measure R
        (inner_metric_space (@euclidean_inner_productP R n)) m) W) m
      (partial_function_source_restrict W (partial_function_total G)) x d /\
    is_partial_exterior_norm m d j /\
    partial_function_graph (@PartialExteriorMaps.value R (R_n R n) (R_n R nu)
      m d hLinear) (xi x) z /\
    (j^-1*pairing z (k (G x)))%:E=t.

(** Source for [is_current_rectifiable_pairing_quotient]: the
    exact scalar auxiliary graph for the 4.1.30
    weighted-area argument, p. 388. It
    preserves source exceptions while permitting scalar zero
    at a genuine critical point. *)
Definition is_current_rectifiable_pairing_quotient (R:realType) n nu m
    (W:set (R_n R n)) (G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (k:R_n R nu->A_m (R_n R nu) R^o m)
    (q:partial_function (R_n R n) (extended_real_line R)):Prop:=
  forall x t,partial_function_graph q x t<->
    @current_rectifiable_pairing_quotient_relation R n nu m W G xi k x t.

(** Source for [current_rectifiable_pairing_quotient_unique]: the
    original auxiliary graph determines its partial scalar
    function uniquely, supporting 4.1.30, p. 388. *)
Theorem current_rectifiable_pairing_quotient_unique (R:realType) n nu m
    (W:set (R_n R n)) (G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (k:R_n R nu->A_m (R_n R nu) R^o m)
    (q p:partial_function (R_n R n) (extended_real_line R)):
  @is_current_rectifiable_pairing_quotient R n nu m W G xi k q->
  @is_current_rectifiable_pairing_quotient R n nu m W G xi k p->q=p.
Proof.
move=>hQ hP;apply:partial_function_graph_extensionality=>x t.
by rewrite (hQ x t) (hP x t).
Qed.
