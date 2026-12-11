(** Federer (1969), 4.1.30, p. 388:
    sum the actual images of the
    original disjoint compact chart currents. Finite
    prefixes have the printed parameter integral,
    their same-index residual mass tends to
    zero, and the earlier bounded-convergence and
    Lipschitz-image laws identify the original action. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import RealMetricBackground
  ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading AlternatingForms
  CurrentSpaces CurrentPointEvaluation CurrentMassSealed SmoothCompactSet
  CharacteristicFunctionSealed TotalScalarCutoff LipschitzUP LipschitzBasic
  FlatCurrentsUP CurrentFlatLipschitzPushforwardSealed
  CurrentFlatImageFiniteSums CurrentFlatImageMassLimit
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction
  PartialFunctionExtensionUP NonnegativePartialRealExtension
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality MeasureRestriction
  MeasureIntegralUP MeasureIntegralAlmostEquality MeasureSubsetIntegral
  SummableRealFunctionUP FiniteSignedRealIntegral RealSubsetIntegralGraph
  SummableCutoffIntegralLimit RealErrorOrderLimit
  HausdorffMeasure MeasureApproximateJacobian RectifiableCompactChartsUP
  RectifiableChartFinitePrefixes CurrentRectifiableFieldUP CurrentRectifiableSourceUP
  CurrentRectifiableSimpleDensityFlat CurrentRectifiableChartCurrents
  CurrentRectifiableChartMassApproximation CurrentRectifiablePairingQuotientSealed
  CurrentRectifiablePairedIntegrands CurrentRectifiableTestFibreIntegral
  CurrentRectifiableTestSourceSummable CurrentRectifiableScalarProductRepresentative
  CurrentRectifiableOneChartImageAction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section RectifiableGlobalImageAction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n nu m:nat.
Local Notation X:=(R_n R n).
Local Notation Y:=(R_n R nu).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R nu)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R nu)).
Local Notation FullX:=(fun _:X=>True).
Local Notation FullY:=(fun _:Y=>True).
Local Notation hX:=(fun (x:X) (_:True)=>norm_full_domain_interior NX x).
Local Notation hY:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Variable K:smooth_compact_set hNX FullX.
Variable xi:X->exterior_power X m.
Variable F:X->Y.
Variable T:@current_space R h2 n FullX hX m.
Hypothesis hXi:@is_current_rectifiable_field R h2 n m FullX K xi.
Hypothesis hT:@is_current_rectifiable_source R h2 n m FullX hX xi T.
Hypothesis hF:@is_metric_lipschitz R
  (inner_metric_space (@euclidean_inner_productP R n))
  (inner_metric_space (@euclidean_inner_productP R nu)) setT F.
Local Notation hLocal:=(metric_lipschitz_is_local hF).
Local Notation hFlatT:=(@current_rectifiable_simple_density_flat R h2 n m
  FullX hX K xi T hXi hT).
Local Notation Push:=(@CurrentFlatLipschitzPushforward.value R h2 n nu m
  FullX FullY hX hY F (fun _ _=>Logic.I) hLocal).
Local Notation Q:=(Push T hFlatT).

(** Source for [current_rectifiable_global_image_action]: the
    first displayed formula of 4.1.30,
    p. 388, in the global plateau
    reduction used by its original compact-source
    proof. Every chart, auxiliary scalar field
    and mass limit is derived. The
    original unnormalised partial integrand retains critical points. *)
Theorem current_rectifiable_global_image_action
    (phi:@current_test_space R h2 nu FullY hY m):
  is_measure_integral (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m)
    (@current_rectifiable_action_integrand R n nu m
      (current_rectifiable_field_locus xi) F xi
      (@current_test_value R h2 nu FullY hY m phi))
    (@current_value R h2 nu FullY hY m Q phi)%:E.
Proof.
pose W:=current_rectifiable_field_locus xi.
pose H:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose hH:=@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose k:=@current_test_value R h2 nu FullY hY m phi.
have[C [psi [L [P [hCover [hPFlat [hPAction hPSupport]]]]]]]:=
  @current_rectifiable_chart_currents_exists R h2 n m FullX hX K xi hXi.
have[hTL [hPrefixFlat hMass]]:=@current_rectifiable_chart_mass_approximation
  R h2 n m FullX hX K L xi C psi P T hXi hT hCover hPFlat hPAction.
pose S N:=\sum_(i:'I_N) P i.
have hPGlobal i:@is_flat_current R h2 n m FullX hX (P i) by exists L;exact:hPFlat.
have hSGlobal N:@is_flat_current R h2 n m FullX hX (S N) by exists L;exact:hPrefixFlat.
have hWeak:=@current_flat_same_index_mass_limit_image_weak
  R h2 n nu m FullX FullY hX hY F (fun _ _=>Logic.I) hLocal L S T
    hPrefixFlat hTL hSGlobal hFlatT hMass.
have[r [a [hR [_ [_ _]]]]]:=@current_rectifiable_original_test_fibre_integral
  R h2 n nu m FullX hX K xi F phi hXi hLocal.
pose jac:=measure_approximate_jacobian (measure_restrict H W) m m
  (partial_function_source_restrict W (partial_function_total F)).
have[J0 [_ hJ0]]:=@nonnegative_partial_real_extension R X jac
  (fun x j hJ=>measure_approximate_jacobian_nonnegative hJ).
pose scalar:=total_scalar_cutoff W (fun x=>r x*J0 x).
have hSourceAlmost:=@current_rectifiable_scalar_product_representative
  R h2 n nu m FullX hX K xi F k r J0 hXi hLocal hR hJ0.
have hSourceSum:=@current_rectifiable_test_source_summable
  R h2 n nu m FullX hX K xi F phi hXi hLocal.
have hScalarSum:summable_real_functions H scalar.
  exact:(@measure_summable_almost_equal R X H hH
    (@current_rectifiable_action_integrand R n nu m W F xi k)
    (real_total_integrand scalar) hSourceSum hSourceAlmost).
pose A:=fun i=>psi i @` C i.
have hDisjoint:forall i j,i!=j->forall x,A i x->A j x->False:=hCover.2.1.
have hTwo:1<(2:R) by rewrite ltr1n.
have hEach i:is_measure_integral H
    (real_total_integrand (total_scalar_cutoff (A i) scalar))
    (@current_value R h2 nu FullY hY m (Push (P i) (hPGlobal i)) phi)%:E.
  have hOne:=@current_rectifiable_one_chart_image_action
    R h2 m n nu (2:R) K xi (C i) (psi i) F hTwo hXi
      (hCover.1 i).1 (hCover.1 i).2 hF (P i) (hPGlobal i) (hPAction i)
      phi r J0 hR hJ0.
  have hOn:forall x,A i x->total_scalar_cutoff (A i) scalar x=r x*J0 x.
    move=>x hAX.
    rewrite (total_scalar_cutoff_on _ hAX) /scalar.
    exact:total_scalar_cutoff_on _ ((hCover.1 i).2 x hAX).
  have hOff:forall x,~A i x->total_scalar_cutoff (A i) scalar x=0.
    move=>x hOutside;exact:total_scalar_cutoff_off _ hOutside.
  exact:((@real_subset_integral_total R X H (A i) (fun x=>r x*J0 x)
    (total_scalar_cutoff (A i) scalar)
    (@current_value R h2 nu FullY hY m (Push (P i) (hPGlobal i)) phi)%:E hOn hOff).1 hOne).
have hPrefixIntegral N:is_measure_integral H
    (real_total_integrand (total_scalar_cutoff (rectifiable_chart_prefix A N) scalar))
    (@current_value R h2 nu FullY hY m (Push (S N) (hSGlobal N)) phi)%:E.
  have hIntegral:=@finite_signed_real_sum_integral R X [the eqType of 'I_N]
    H hH (index_enum 'I_N)
    (fun i x=>(total_scalar_cutoff (A i) scalar x:real_line_metric R))
    (fun i=>@current_value R h2 nu FullY hY m (Push (P i) (hPGlobal i)) phi)
    (fun i _=>hEach i).
  have hField:(fun x=>\sum_(i:'I_N) total_scalar_cutoff (A i) scalar x)=
      total_scalar_cutoff (rectifiable_chart_prefix A N) scalar.
    apply:funext=>x.
    have hComponents:(\sum_(i:'I_N) total_scalar_cutoff (A i) scalar x)=
        \sum_(i:'I_N) @CharacteristicFunction.value R X (A i) x*:(scalar x:R^o).
      apply:eq_bigr=>i _;change (scalar x*@CharacteristicFunction.value R X (A i) x=
        @CharacteristicFunction.value R X (A i) x*scalar x);exact:mulrC.
    rewrite hComponents.
    case:(pselect (rectifiable_chart_prefix A N x))=>hAX.
    - by rewrite (@rectifiable_chart_prefix_vector_on R X R^o A scalar hDisjoint N x hAX)
        (total_scalar_cutoff_on _ hAX).
    - by rewrite (@rectifiable_chart_prefix_vector_off R X R^o A scalar N x hAX)
        (total_scalar_cutoff_off _ hAX).
  have hPushSum:=@current_flat_same_index_image_finite_sum
    R h2 n nu m FullX FullY hX hY F (fun _ _=>Logic.I) hLocal L
      [the finType of 'I_N] (fun i=>P i) (fun i=>hPFlat i)
      (fun i=>hPGlobal i) (hSGlobal N).
  have hValue:@current_value R h2 nu FullY hY m (Push (S N) (hSGlobal N)) phi=
      \sum_(i:'I_N) @current_value R h2 nu FullY hY m (Push (P i) (hPGlobal i)) phi.
    have hPush:Push (S N) (hSGlobal N)=
        \sum_(i:'I_N) Push (P i) (hPGlobal i):=hPushSum.
    rewrite hPush.
    pose E:=@current_point_evaluation R h2 nu m FullY hY phi.
    change (hom_as_linear E (\sum_(i:'I_N) Push (P i) (hPGlobal i))=
      \sum_(i:'I_N) hom_as_linear E (Push (P i) (hPGlobal i))).
    exact:linear_sum.
  by rewrite hField -hValue in hIntegral.
have hCoverage:measure_almost_everywhere H
    [set x|scalar x=0 \/ exists N,rectifiable_chart_prefix A N x].
  have hCovered:measure_almost_everywhere H [set x|W x->(\bigcup_i A i) x].
    exact:(measure_almost_everywhere_on_implication H W _).1 hCover.2.2.
  apply:(measure_almost_everywhere_mono hH _ hCovered)=>x hAt.
  case:(pselect (W x))=>hWX.
  - have[i _ hAX]:=hAt hWX.
    right;exists i.+1,i;split;first exact:ltnSn;exact:hAX.
  - left;exact:total_scalar_cutoff_off _ hWX.
have hScalarIntegral:=@summable_cutoff_prescribed_integral_limit R X H hH
  scalar (fun N=>rectifiable_chart_prefix A N)
  (fun N=>@current_value R h2 nu FullY hY m (Push (S N) (hSGlobal N)) phi)
  (@current_value R h2 nu FullY hY m Q phi) hScalarSum
  (@rectifiable_chart_prefix_increasing _ A) hCoverage hPrefixIntegral
  (real_error_extended_order_limit (hWeak phi)).
exact:(@measure_integral_almost_equal R X H hH (real_total_integrand scalar)
  (@current_rectifiable_action_integrand R n nu m W F xi k)
  (@current_value R h2 nu FullY hY m Q phi)%:E hScalarIntegral
  (measure_almost_equal_sym hSourceAlmost)).
Qed.
End RectifiableGlobalImageAction.
