(** Federer (1969), 4.1.30, p. 388:
    a total scalar auxiliary for the
    weighted-coarea source preserves its actual partial
    product almost everywhere. The intrinsic Jacobian
    retains its original domain; zero extension
    is only outside the literal W. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import NormDifferentialUP
  RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms SmoothCompactSet LipschitzUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction
  PartialFunctionExtensionUP PartialZeroExtension PartialDensityProduct
  PartialFunctionPostcomposition TotalScalarCutoff SummableRealFunctionUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  MeasureRestriction RestrictedAlmostEverywhere MeasurableFunctionUP
  HausdorffMeasure MeasureApproximateJacobian RectifiableCoareaIntegrands
  CurrentRectifiableFieldUP CurrentRectifiablePairingQuotientSealed
  CurrentRectifiableJacobianMeasurable CurrentRectifiableSourceCoareaAgreement
  CurrentRectifiablePairedIntegrands.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_scalar_product_representative]:
    the auxiliary real product used to
    sum the original chart integrals in
    4.1.30, p. 388. The public
    conclusion compares the actual unnormalised pairing
    with this scalar representative; it changes
    no normalized vector or derivative domain. *)
Theorem current_rectifiable_scalar_product_representative
    (R:realType) (h2:(1+1:R)!=0) n nu m
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (G:R_n R n->R_n R nu)
    (k:R_n R nu->A_m (R_n R nu) R^o m) (r J0:R_n R n->R):
  @is_current_rectifiable_field R h2 n m U K xi->
  @is_locally_metric_lipschitz R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R nu))) U G->
  is_partial_function_total_extension
    (@CurrentRectifiablePairingQuotient.value R n nu m
      (current_rectifiable_field_locus xi) G xi k) (fun x=>(r x)%:E)->
  is_partial_function_total_extension
    (measure_approximate_jacobian (measure_restrict (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m)
        (current_rectifiable_field_locus xi)) m m
      (partial_function_source_restrict (current_rectifiable_field_locus xi)
        (partial_function_total G))) J0->
  measure_almost_equal (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m)
    (@current_rectifiable_action_integrand R n nu m
      (current_rectifiable_field_locus xi) G xi k)
    (real_total_integrand (total_scalar_cutoff (current_rectifiable_field_locus xi)
      (fun x=>r x*J0 x))).
Proof.
move=>hXi hLocal hR hJ0.
pose X:=inner_metric_space (@euclidean_inner_productP R n).
pose H:=@hausdorff_measure R X m.
pose hH:=@hausdorff_measure_is_measure R X m.
pose W:=current_rectifiable_field_locus xi.
pose g:=partial_function_source_restrict W (partial_function_total G).
pose jac:=measure_approximate_jacobian (measure_restrict H W) m m g.
have hMeas:=(@current_rectifiable_original_jacobian_measurable
  R h2 n nu m U hU K xi G hXi hLocal).1.
have hDomain:measure_almost_everywhere H [set x|W x->partial_function_domain jac x].
  exact:(restricted_almost_everywhere_iff _ _ _).1 (measurable_function_domain hMeas).
have hProduct:measure_almost_equal H
    (rectifiable_coarea_source_integrand m m W g
      (partial_function_source_restrict W (real_total_integrand r)))
    (real_total_integrand (total_scalar_cutoff W (fun x=>r x*J0 x))).
  apply:(measure_almost_everywhere_mono hH _ hDomain)=>x hAt.
  case:(pselect (W x))=>hWX.
  - have[j hJ]:=hAt hWX.
    have hValue:J0 x=j:=hJ0 x j hJ.
    exists (r x*j)%:E;split.
    + apply:(partial_function_zero_extension_on _ _ _ hWX).2.
      apply:(partial_density_product_graph _ _ _ _).2.
      exists (r x)%:E,j%:E;split.
      * split;first exact:hWX;by apply/real_total_integrand_graph.
      * split;first by exists j;split.
        by rewrite -EFinM.
    + apply/real_total_integrand_graph.
      by rewrite (total_scalar_cutoff_on _ hWX) hValue.
  - exists 0%E;split.
    + exact:(partial_function_zero_extension_off _ _ _ hWX).2 (erefl 0%E).
    + apply/real_total_integrand_graph;by rewrite (total_scalar_cutoff_off _ hWX).
have hSource:=@current_rectifiable_source_coarea_almost_equal
  R h2 n nu m U hU K xi G k r hXi hLocal hR.
exact:(measure_almost_equal_trans hH (measure_almost_equal_sym hSource) hProduct).
Qed.
