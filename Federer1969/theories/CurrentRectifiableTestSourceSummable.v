(** Federer (1969), 4.1.30, p. 388:
    the original source test pairing is
    summable. The scalar auxiliary is L1
    and the preceding compact-chart proof bounds
    the intrinsic Jacobian almost everywhere. Their
    product has a finite L1 majorant. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureRestriction NormDifferentialUP
  RealNormUP NormMetric NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AlternatingForms CurrentSpaces
  SmoothCompactSet LipschitzUP PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourceRestriction PartialFunctionPostcomposition
  PartialFunctionExtensionUP PartialZeroExtension PartialDensityProduct
  PartialAbsolutePartsGraph PartialExtendedOrderLoci
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralAlmostEquality MeasurableFunctionUP MeasureAbsoluteSummability
  SummableRealFunctionUP SummableRealArithmetic HausdorffMeasure
  MeasureApproximateJacobian RectifiableCoareaIntegrands
  CurrentRectifiableFieldUP CurrentRectifiablePairingQuotientSealed
  CurrentRectifiablePairingQuotientTestSummable CurrentRectifiableJacobianBound
  CurrentRectifiablePairedIntegrands CurrentRectifiableSourceCoareaAgreement
  CurrentRectifiableTestFibreIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_test_source_summable]: finiteness
    of the first displayed integral in
    4.1.30, p. 388. The original
    field, locally Lipschitz map and actual
    target test imply the conclusion; no
    boundedness or integrability assumption on the
    image density is added. *)
Theorem current_rectifiable_test_source_summable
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
  is_measure_summable (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m)
    (@current_rectifiable_action_integrand R n nu m W G xi k).
Proof.
move=>hXi hLocal W k.
pose X:=inner_metric_space (@euclidean_inner_productP R n).
pose H:=@hausdorff_measure R X m.
pose hH:=@hausdorff_measure_is_measure R X m.
pose q:=@CurrentRectifiablePairingQuotient.value R n nu m W G xi k.
pose g:=partial_function_source_restrict W (partial_function_total G).
pose jac:=measure_approximate_jacobian (measure_restrict H W) m m g.
have[r [a [hExtension [_ [hSource hTarget]]]]]:=
  @current_rectifiable_original_test_fibre_integral R h2 n nu m U hU K xi G phi
    hXi hLocal.
have hQSum:=@current_rectifiable_pairing_quotient_test_summable
  R h2 n nu m U hU K xi G phi hXi hLocal.
have hRAlmost:measure_almost_equal H q (real_total_integrand r).
  have[b hB]:=hQSum.
  apply:(measure_almost_everywhere_mono hH _
    (measurable_function_domain hB.1))=>x [t hT].
  exists t;split;first exact:hT.
  apply/real_total_integrand_graph;exact:hExtension x t hT.
have hRSum:=measure_summable_almost_equal hH hQSum hRAlmost.
have hAbsR:=@summable_real_absolute R X H hH r hRSum.
have[C [hC hJacBound]]:=@current_rectifiable_original_jacobian_bound
  R h2 n nu m U hU K xi G hXi hLocal.
pose product:=rectifiable_coarea_source_integrand m m W g
  (partial_function_source_restrict W (real_total_integrand r)).
pose majorant:=real_total_integrand (fun x=>C*`|r x|).
have hMajorant:is_measure_summable H majorant.
  exact:(@summable_real_scale R X H hH (fun x=>`|r x|) C hAbsR).
have hAll:=measure_almost_everywhere_and hH hJacBound
  (measurable_function_domain hSource.1).
have hBound:measure_almost_everywhere H
    (partial_extended_le_locus (partial_extended_function_absolute_value product) majorant).
  apply:(measure_almost_everywhere_mono hH _ hAll)=>x [hBoundX [v hV]].
  exists (`|v|)%E,(C*`|r x|)%:E;split.
  - exists v;by split.
  - split;first by apply/real_total_integrand_graph.
    case:(pselect (W x))=>hWX.
    + have hInside:=(partial_function_zero_extension_on _ _ _ hWX).1 hV.
      have[u [b [hUValue [hBValue hProduct]]]]:=
        (partial_density_product_graph _ _ _ _).1 hInside.
      have hR:(r x)%:E=u:=(real_total_integrand_graph r x u).1 hUValue.2.
      have[j [hJ hE]]:=hBValue.
      have hValue:v=(r x*j)%:E by rewrite -hProduct -hR -hE -EFinM.
      have hPositive:=measure_approximate_jacobian_nonnegative hJ.
      rewrite hValue abse_EFin lee_fin normrM (ger0_norm hPositive).
      have hJBound : j <= C := @hBoundX hWX j hJ.
      have hProductBound := ler_wpM2l (normr_ge0 (r x)) hJBound.
      rewrite (mulrC C `|r x|); exact hProductBound.
    + have hZero:v=0%E:=(partial_function_zero_extension_off _ _ _ hWX).1 hV.
      rewrite hZero abse0 lee_fin.
      exact:mulr_ge0 (ltW hC) (normr_ge0 (r x)).
have hProductSum:=(measure_dominated_summable hH hSource.1 hMajorant hBound).1.
have hAgreement:=@current_rectifiable_source_coarea_almost_equal
  R h2 n nu m U hU K xi G k r hXi hLocal hExtension.
exact:(measure_summable_almost_equal hH hProductSum hAgreement).
Qed.
