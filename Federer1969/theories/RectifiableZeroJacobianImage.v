(** Federer (1969), 3.2.22(3), p. 258,
    applied in 4.1.30, p. 388:
    the original intrinsic m-Jacobian-zero source
    has null m-dimensional target image. Use
    the existing measurable-subset coarea formula with
    mu=m, H^0 counting measure and the
    earlier zero-multiplicity-integral criterion. *)
From mathcomp Require Import boolp all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  RealMetricBackground ExtendedRealOrderTopology LipschitzUP RectifiableSetUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages
  PartialFunctionExtensionUP PartialFunctionSourceRestriction PartialZeroExtension
  MeasureUP MeasureFiniteClosure MeasureRestriction MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureIntegralUniqueness MeasureSubsetIntegral
  MeasurableFunctionUP MeasurableFunctionBorel TopologicalBorel SummableRealFunctionUP
  LatticeL1ApproximationLaws HausdorffMeasure HausdorffCountingMeasure
  MeasureApproximateJacobian RectifiableCoareaJacobianMeasurable
  RectifiableCoareaSubsetFormula TotalScalarCutoff MappingMultiplicity
  NullMultiplicityIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [rectifiable_zero_intrinsic_jacobian_image_null]:
    the singular-image exclusion used for the normalized
    fibre summands in 4.1.30, p. 388,
    from 3.2.22(3), p. 258. The
    source set and Jacobian are exactly those
    of the original rectifiable map. All degrees
    remain valid, and no differential field or
    critical-image theorem is assumed. *)
Theorem rectifiable_zero_intrinsic_jacobian_image_null (R:realType) m n nu
    (W:set (R_n R n)) (Z:set (R_n R nu))
    (F:R_n R n->R_n R nu) (J:R_n R n->R):
  @is_measure_m_rectifiable R (inner_metric_space (@euclidean_inner_productP R n))
    (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m) m W->
  measure_measurable (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m) W->
  @is_measure_m_rectifiable R (inner_metric_space (@euclidean_inner_productP R nu))
    (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m) m Z->
  measure_measurable (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R nu)) m) Z->
  @is_metric_lipschitz R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R nu)) setT F->
  (forall x,W x->Z (F x))->(forall x,0<=J x)->
  is_partial_function_total_extension
    (measure_approximate_jacobian
      (measure_restrict (@hausdorff_measure R
        (inner_metric_space (@euclidean_inner_productP R n)) m) W) m m
      (partial_function_source_restrict W (partial_function_total F))) J->
  @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m
    (F @` [set x|W x /\ J x=0])=0.
Proof.
move=>hRectW hW hRectZ hZ hF hRange hPositive hJ.
pose X:=R_n R n.
pose Y:=R_n R nu.
pose rho:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose gamma:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m.
pose hRho:=@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose hGamma:=@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m.
pose p:=total_scalar_cutoff W J.
pose A:set X:=[set x|W x /\ J x=0].
have hP:=@rectifiable_coarea_jacobian_cutoff_measurable R m n m nu W Z F J
  hRectW hW hRectZ hZ hF hRange hPositive hJ.
have hClosed:@closed [the topologicalType of real_line_metric R] [set r|r=0].
  apply:accessible_closed_set1;apply:hausdorff_accessible;exact:metric_hausdorff.
have hZeroMeas:=@measurable_function_borel_preimage R X (real_line_metric R) rho hRho
  (partial_function_total p) hP [set r|r=0] (closed_borel_set hClosed).
rewrite partial_function_total_preimage in hZeroMeas.
have hASet:A=W `&` [set x|p x=0].
  apply/seteqP;split.
  - move=>x [hWX hZero];split;first exact:hWX.
    exact: eq_trans (total_scalar_cutoff_on J hWX) hZero.
  - move=>x [hWX hZero];split;first exact:hWX.
    exact: eq_trans (esym (total_scalar_cutoff_on J hWX)) hZero.
have hA:measure_measurable rho A.
  rewrite hASet.
  exact (@measure_measurable_intersection R X rho hRho W [set x:X | p x = 0] hW hZeroMeas).
have[a [hSource hTarget]]:=@rectifiable_coarea_subset_formula R m n m nu W A Z F J
  (leqnn m) (fun x hx=>hx.1) hA hRectW hW hRectZ hZ hF hRange hPositive hJ.
pose source:=partial_function_zero_extension (0%E : extended_real_line R) A
  (partial_function_total (fun x=>(J x)%:E:extended_real_line R)).
have hGraph:forall x z,partial_function_graph
    (real_total_integrand (fun _:X=>0%R)) x z<->partial_function_graph source x z.
  move=>x z;rewrite real_total_integrand_graph /source partial_function_zero_extension_graph.
  split.
  - move=>hZero;case:(pselect (A x))=>hAX.
    + left;split;first exact:hAX.
      change ((J x)%:E=z);by rewrite hAX.2.
    + right;split;first exact:hAX.
      exact:esym hZero.
  - move=>[[hAX hValue]|[_ hValue]].
    + change ((J x)%:E=z) in hValue;by rewrite hAX.2 in hValue.
    + exact:esym hValue.
have hSourceZero:=@measure_integral_graph_equivalent R X rho
  (real_total_integrand (fun _:X=>0%R)) source 0%E hGraph
  (@real_total_zero_integral R X rho hRho).
have hValue:a=0%E:=measure_integral_unique hSource hSourceZero.
have hCounts:(fun y=>(@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) (m-m)
    (mapping_fibre F A y):extended_real_line R))=
    (fun y=>(@mapping_multiplicity R X Y F A y:extended_real_line R)).
  apply:funext=>y;by rewrite subnn hausdorff_zero_counting_measure.
rewrite hCounts hValue in hTarget.
exact:(@null_multiplicity_integral_image_null R X Y F A gamma hGamma hTarget).
Qed.
