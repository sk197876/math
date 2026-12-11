(** Federer (1969), 4.1.30, p. 388:
    apply the original weighted-coarea theorem
    3.2.22(3), p. 258, to the
    actual scalar pairing quotient. An auxiliary
    real representative preserves every original scalar
    value and has exactly W as
    its restricted domain. The original vector
    summand remains partial at critical points. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ExtendedRealOrderTopology NormDifferentialUP SummableRealFunctionUP
  RealNormUP NormMetric NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AlternatingForms AlternatingPairing CurrentSpaces
  SmoothCompactSet LipschitzUP PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourceRestriction PartialFunctionExtensionUP
  MeasureUP MeasureIntegralUP MeasureSubsetIntegral HausdorffMeasure
  RectifiableCoareaUP RectifiableCoareaIntegrands SupportedSummableRealExtension
  CurrentRectifiableFieldUP CurrentRectifiableFieldLocus CurrentRectifiableCoarea
  CurrentRectifiablePairingQuotientUP CurrentRectifiablePairingQuotientSealed
  CurrentRectifiablePairingQuotientLaws CurrentRectifiablePairingQuotientTestSummable.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_original_test_coarea]: the
    original coarea identity used in the
    proof of 4.1.30, p. 388.
    Its source and target are the
    literal W and G(W), and its
    partial map is exactly g=G|W.
    No weighted identity or target-integrability assumption
    is added to the original data. *)
Theorem current_rectifiable_original_test_coarea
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
  let g:=partial_function_source_restrict W (partial_function_total G) in
  let k:=@current_test_value R h2 nu (fun _:R_n R nu=>True)
    (fun (y:R_n R nu) (_:True)=>norm_full_domain_interior
      (inner_norm (@euclidean_inner_productP R nu)) y) m phi in
  exists r:R_n R n->R,exists a:extended_real_line R,
    is_partial_function_total_extension
      (@CurrentRectifiablePairingQuotient.value R n nu m W G xi k)
      (fun x=>(r x)%:E) /\
    (forall x,~W x->r x=0) /\
    is_measure_integral (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m)
      (rectifiable_coarea_source_integrand m m W g
        (partial_function_source_restrict W (real_total_integrand r))) a /\
    is_measure_subset_integral (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R nu)) m) (G @` W)
      (rectifiable_coarea_fibre_integral m m g
        (partial_function_source_restrict W (real_total_integrand r))) a.
Proof.
move=>hXi hLocal W g k.
pose H:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose hH:=@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose q:=@CurrentRectifiablePairingQuotient.value R n nu m W G xi k.
have hW:=@current_rectifiable_locus_measurable R h2 n m U K xi hXi.
have hSummable:=@current_rectifiable_pairing_quotient_test_summable
  R h2 n nu m U hU K xi G phi hXi hLocal.
have hFinite x t:partial_function_graph q x t->exists r:R,t=r%:E.
  move=>hValue.
  have[[hOutside hZero]|[d [hLinear [j [z [_ [_ [_ [_ hFormula]]]]]]]]]:=
    (@CurrentRectifiablePairingQuotient.laws R n nu m W G xi k x t).1 hValue.
  - exists 0;exact:hZero.
  - exists (j^-1*pairing z (k (G x)));exact:esym hFormula.
have[r [hExtension [_ [hOutside hWeight]]]]:=
  @supported_summable_real_extension R (R_n R n) H hH W q hW hSummable
    (fun x hx=>@current_rectifiable_pairing_quotient_outside R n nu m W G xi k x hx)
    hFinite.
pose weight:=partial_function_source_restrict W (real_total_integrand r).
have hDomain:partial_function_domain weight=W.
  apply/seteqP;split=>x.
  - by move=>[t [hx _]].
  - move=>hx;exists (r x)%:E;split;first exact:hx.
    by apply/real_total_integrand_graph.
have hCoarea:=@current_rectifiable_original_coarea R h2 n nu m U hU K xi G hXi hLocal.
have[a [hSource hTarget]]:=@rectifiable_coarea_integral_law R m n m nu W (G @` W)
  g hCoarea weight hDomain hWeight.
exists r,a;split;first exact:hExtension.
split;first exact:hOutside.
by split.
Qed.
