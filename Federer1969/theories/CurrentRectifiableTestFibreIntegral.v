(** Federer (1969), 4.1.30, p. 388:
    the weighted-coarea identity gives an
    actual scalar integral of the original
    full-fibre image density for every target
    test. Its finite nonzero fibres and
    every defined summand are derived from
    the original data. The carrier is
    the literal image G(W). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import ExtendedRealOrderTopology NormDifferentialUP SummableRealFunctionUP
  RealNormUP NormMetric NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AlternatingForms AlternatingPairing PairingLinear
  CurrentSpaces SmoothCompactSet LipschitzUP PartialFunctionUP
  PartialFunctionBasic PartialFunctionSourceRestriction PartialFunctionExtensionUP
  PartialFunctionSourcePostcomposition PartialZeroExtension PartialMappingMultiplicity
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralAlmostEquality MeasureSubsetIntegral HausdorffMeasure
  HausdorffCountingMeasure CountingMeasure RectifiableSetUP RectifiableCoareaUP
  RectifiableCoareaIntegrands CurrentRectifiableFieldUP CurrentRectifiableCoarea
  CurrentRectifiableCoareaTest CurrentRectifiableCoareaFibre
  CurrentRectifiablePairingQuotientSealed
  CurrentRectifiableImageDensity CurrentRectifiableImageDensityDomain
  CurrentRectifiableImageOutside CurrentRectifiablePairedIntegrands.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_original_test_fibre_integral]: the
    second displayed integral in 4.1.30,
    p. 388, identified with the
    preceding actual weighted-coarea source integral.
    The final current-action proof identifies their
    common value; no measurable or summable
    target-density hypothesis is imposed here. *)
Theorem current_rectifiable_original_test_fibre_integral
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
    is_measure_integral (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R nu)) m)
      (@current_rectifiable_image_pairing R h2 n nu m W G xi k) a.
Proof.
move=>hXi hLocal W g k.
pose X:=inner_metric_space (@euclidean_inner_productP R n).
pose Y:=inner_metric_space (@euclidean_inner_productP R nu).
pose H:=@hausdorff_measure R Y m.
pose hH:=@hausdorff_measure_is_measure R Y m.
pose Z:=G @` W.
pose eta:=@current_rectifiable_image_density R h2 n nu m W G xi.
have[r [a [hExtension [hOutside [hSource hTarget]]]]]:=
  @current_rectifiable_original_test_coarea R h2 n nu m U hU K xi G phi hXi hLocal.
have hCoarea:=@current_rectifiable_original_coarea R h2 n nu m U hU K xi G hXi hLocal.
have hFibres:=rectifiable_coarea_fibre_law hCoarea.
have hFinite:measure_almost_everywhere_on H Z
    [set y|finite_set [set x|W x /\ G x=y]].
  apply:(measure_almost_everywhere_on_implication _ _ _).2.
  apply:(measure_almost_everywhere_mono hH _
    ((measure_almost_everywhere_on_implication _ _ _).1 hFibres))=>y hAt hZ.
  have hMass:=((hAt hZ).1).2.
  change (is_true ((@hausdorff_measure R X (m-m)%N (partial_mapping_fibre g y) < +oo)%E)) in hMass.
  rewrite subnn in hMass.
  have hSet:partial_mapping_fibre g y=[set x|W x /\ G x=y] by reflexivity.
  rewrite hSet hausdorff_zero_counting_measure in hMass.
  apply:contrapT=>hNotFinite.
  have hInfinite:=@counting_measure_infinite R X [set x|W x /\ G x=y] hNotFinite.
  by rewrite hInfinite ltxx in hMass.
have hEtaDomain:=@current_rectifiable_image_density_conull_domain R h2 n nu m
  U hU K xi G hXi hLocal.
have hBoth:=measure_almost_everywhere_and hH hEtaDomain
  ((measure_almost_everywhere_on_implication _ _ _).1 hFinite).
have hAgreement:measure_almost_equal H
    (partial_function_zero_extension (0%E : extended_real_line R) Z
      (rectifiable_coarea_fibre_integral m m g
        (partial_function_source_restrict W (real_total_integrand r))))
    (@current_rectifiable_image_pairing R h2 n nu m W G xi k).
  apply:(measure_almost_everywhere_mono hH _ hBoth)=>y [hDomain hFiniteY].
  case:(pselect (Z y))=>hZ.
  - have[v hV]:=hDomain.
    exists (pairing v (k y))%:E;split.
    + apply:(partial_function_zero_extension_on _ _ _ hZ).2.
      exact:(@current_rectifiable_original_coarea_fibre_value R n nu m W G xi k r y v
        hExtension hOutside (hFiniteY hZ)
        ((@current_rectifiable_image_density_graph R h2 n nu m W G xi y v).1 hV)).
    + apply:(@current_rectifiable_image_pairing_graph R h2 n nu m W G xi k y _).2.
      exists v;by split.
  - exists 0%E;split.
    + exact:(partial_function_zero_extension_off _ _ _ hZ).2 (erefl 0%E).
    + apply:(@current_rectifiable_image_pairing_graph R h2 n nu m W G xi k y _).2.
      exists 0;split;first exact:(@current_rectifiable_image_density_outside
        R h2 n nu m W G xi y hZ).
      by rewrite -pairing_leftE linear0.
exists r,a;split;first exact:hExtension.
split;first exact:hOutside.
split;first exact:hSource.
exact:(@measure_integral_almost_equal R Y H hH _ _ a hTarget hAgreement).
Qed.
