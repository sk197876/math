(** Federer (1969), 4.1.30, p. 388:
    both original scalar integrals have the
    same actual value. The unnormalised approximate
    exterior image retains critical points; the
    full-fibre density retains its genuine partial
    summation domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ExtendedRealOrderTopology NormDifferentialUP
  RealNormUP NormMetric NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AlternatingForms CurrentSpaces
  SmoothCompactSet LipschitzUP PartialFunctionUP MeasureUP
  MeasureIntegralUP MeasureIntegralAlmostEquality HausdorffMeasure
  CurrentRectifiableFieldUP CurrentRectifiablePairedIntegrands
  CurrentRectifiableSourceCoareaAgreement CurrentRectifiableTestFibreIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_original_scalar_integrals]: the
    two displayed integrals in 4.1.30,
    p. 388, before identifying their common
    value with the actual image-current action.
    Every integrability statement is derived from
    the original field, local map and
    target test; no image-density premise is imposed. *)
Theorem current_rectifiable_original_scalar_integrals
    (R:realType) (h2:(1+1:R)!=0) n nu m
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (G:R_n R n->R_n R nu)
    (phi:@current_test_space R h2 nu (fun _:R_n R nu=>True)
      (fun (y:R_n R nu) (_:True)=>norm_full_domain_interior
        (inner_norm (@euclidean_inner_productP R nu)) y) m):
  @is_current_rectifiable_field R h2 n m U K xi->
  @is_locally_metric_lipschitz R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R nu))) U G->
  let W:=current_rectifiable_field_locus xi in
  let k:=@current_test_value R h2 nu (fun _:R_n R nu=>True)
    (fun (y:R_n R nu) (_:True)=>norm_full_domain_interior
      (inner_norm (@euclidean_inner_productP R nu)) y) m phi in
  exists a:extended_real_line R,
    is_measure_integral (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m)
      (@current_rectifiable_action_integrand R n nu m W G xi k) a /\
    is_measure_integral (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R nu)) m)
      (@current_rectifiable_image_pairing R h2 n nu m W G xi k) a.
Proof.
move=>hXi hLocal W k.
pose X:=inner_metric_space (@euclidean_inner_productP R n).
pose H:=@hausdorff_measure R X m.
pose hH:=@hausdorff_measure_is_measure R X m.
have[r [a [hExtension [_ [hSource hTarget]]]]]:=
  @current_rectifiable_original_test_fibre_integral R h2 n nu m U hU K xi G phi
    hXi hLocal.
have hAgreement:=@current_rectifiable_source_coarea_almost_equal
  R h2 n nu m U hU K xi G k r hXi hLocal hExtension.
exists a;split;last exact:hTarget.
exact:(measure_integral_almost_equal hH hSource hAgreement).
Qed.
