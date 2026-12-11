(** Federer (1969), 4.1.30, p. 388:
    both literal displayed scalar integrals are
    finite and equal for every actual
    target test. The conclusion uses the
    original partial exterior coefficient and full-fibre
    density, with no prior target-density hypothesis. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import NormDifferentialUP
  RealNormUP NormMetric NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AlternatingForms CurrentSpaces
  SmoothCompactSet LipschitzUP PartialFunctionUP MeasureUP
  MeasureIntegralUP MeasureIntegralUniqueness HausdorffMeasure
  CurrentRectifiableFieldUP CurrentRectifiablePairedIntegrands
  CurrentRectifiableOriginalScalarIntegrals CurrentRectifiableTestSourceSummable.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_finite_scalar_integrals]: both
    displayed integral values in 4.1.30,
    p. 388, are real. Summability
    follows from the preceding coarea proof
    and original compact-chart bound, rather than
    an added finite-image or current-action premise. *)
Theorem current_rectifiable_finite_scalar_integrals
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
  exists a:R,
    is_measure_integral (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m)
      (@current_rectifiable_action_integrand R n nu m W G xi k) a%:E /\
    is_measure_integral (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R nu)) m)
      (@current_rectifiable_image_pairing R h2 n nu m W G xi k) a%:E.
Proof.
move=>hXi hLocal W k.
have[a [hSource hTarget]]:=@current_rectifiable_original_scalar_integrals
  R h2 n nu m U hU K xi G phi hXi hLocal.
have[b hB]:=@current_rectifiable_test_source_summable
  R h2 n nu m U hU K xi G phi hXi hLocal.
have hValue:a=b%:E:=measure_integral_unique hSource hB.
exists b;by rewrite -hValue;split.
Qed.
