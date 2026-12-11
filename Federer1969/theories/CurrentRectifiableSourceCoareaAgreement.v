(** Federer (1969), 4.1.30, p. 388:
    the literal weighted-coarea source integrand
    agrees almost everywhere with the actual
    unnormalised image pairing. Critical points
    contribute zero by the preceding chart
    exterior law, without defining the normalized
    vector quotient there. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import NormDifferentialUP SummableRealFunctionUP
  RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing PairingLinear
  SmoothCompactSet LipschitzUP PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourceRestriction PartialFunctionPostcomposition
  PartialFunctionExtensionUP PartialZeroExtension PartialDensityProduct
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  HausdorffMeasure MeasureApproximateJacobian MeasureApproximateJacobianLaws
  RectifiableCoareaIntegrands CurrentRectifiableFieldUP
  CurrentRectifiableGoodChart CurrentRectifiableApproximateDifferentialDomain
  CurrentRectifiableDifferentialImageUP CurrentRectifiableDifferentialImageSealed
  CurrentRectifiableDifferentialImageDomain CurrentRectifiablePairingQuotientSealed
  CurrentRectifiableQuotientProduct CurrentRectifiablePairedIntegrands.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_source_coarea_almost_equal]:
    the first two integrals in the
    proof of 4.1.30, p. 388.
    The scalar representative preserves every defined
    auxiliary quotient value. All original source
    and Jacobian domains remain partial. *)
Theorem current_rectifiable_source_coarea_almost_equal
    (R:realType) (h2:(1+1:R)!=0) n nu m
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (G:R_n R n->R_n R nu)
    (k:R_n R nu->A_m (R_n R nu) R^o m) (r:R_n R n->R):
  @is_current_rectifiable_field R h2 n m U K xi->
  @is_locally_metric_lipschitz R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R nu))) U G->
  is_partial_function_total_extension
    (@CurrentRectifiablePairingQuotient.value R n nu m
      (current_rectifiable_field_locus xi) G xi k) (fun x=>(r x)%:E)->
  let W:=current_rectifiable_field_locus xi in
  let g:=partial_function_source_restrict W (partial_function_total G) in
  measure_almost_equal
    (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m)
    (rectifiable_coarea_source_integrand m m W g
      (partial_function_source_restrict W (real_total_integrand r)))
    (@current_rectifiable_action_integrand R n nu m W G xi k).
Proof.
move=>hXi hLocal hExtension W g.
pose X:=inner_metric_space (@euclidean_inner_productP R n).
pose H:=@hausdorff_measure R X m.
pose hH:=@hausdorff_measure_is_measure R X m.
pose mu:=measure_restrict H W.
pose hMu:=measure_restrict_is_measure hH W.
pose jac:=measure_approximate_jacobian mu m m g.
have hGood:=(measure_almost_everywhere_on_implication _ _ _).1
  (@current_rectifiable_good_chart_almost R h2 n nu m U hU K xi G hXi hLocal).
have hTangent:=(measure_almost_everywhere_on_implication _ _ _).1
  (current_rectifiable_field_tangent hXi).
have hApprox:=(measure_almost_everywhere_on_implication _ _ _).1
  (@current_rectifiable_approximate_differential_almost R h2 n nu m
    U hU K xi G hXi hLocal).
have hJac:measure_almost_everywhere H [set x|W x->partial_function_domain jac x].
  apply:(measure_almost_everywhere_mono hH _ hApprox)=>x hAt hW.
  have[j hJ]:=@measure_approximate_jacobian_value_exists R n nu mu m m g x
    hMu (hAt hW).
  exists j;exact:(measure_approximate_jacobian_graph _ _ _ _ _ _).2 hJ.
have hDomain:=@current_rectifiable_differential_image_conull_domain
  R h2 n nu m U hU K xi G hXi hLocal.
have hAll:=measure_almost_everywhere_and hH hDomain
  (measure_almost_everywhere_and hH hGood
    (measure_almost_everywhere_and hH hTangent hJac)).
apply:(measure_almost_everywhere_mono hH _ hAll)=>x [hValue [hGoodX [hTangentX hJacX]]].
case:(pselect (W x))=>hWX.
- have[C [psi [hUniform hChart]]]:=hGoodX hWX.
  have[v hV]:=hValue.
  have[j hJ]:=hJacX hWX.
  have hProduct:=@current_rectifiable_quotient_times_jacobian R h2 m n nu
    W C psi G xi k r x j v hWX hChart (hTangentX hWX).1
      (hTangentX hWX).2 hExtension hV hJ.
  exists (pairing v (k (G x)))%:E;split.
  + apply:(partial_function_zero_extension_on _ _ _ hWX).2.
    apply:(partial_density_product_graph _ _ _ _).2.
    exists (r x)%:E,j%:E;split.
    * split;first exact:hWX;by apply/real_total_integrand_graph.
    * split.
      -- exists j;by split.
      -- by rewrite -EFinM hProduct.
  + apply:(@current_rectifiable_action_integrand_graph R n nu m W G xi k x _).2.
    exists v;by split.
- exists 0%E;split.
  + exact:(partial_function_zero_extension_off _ _ _ hWX).2 (erefl 0%E).
  + apply:(@current_rectifiable_action_integrand_graph R n nu m W G xi k x _).2.
    exists 0;split.
    * apply:(@CurrentRectifiableDifferentialImage.laws R n nu m W G xi x 0).2.
      left;by split.
    * by rewrite -pairing_leftE linear0.
Qed.
