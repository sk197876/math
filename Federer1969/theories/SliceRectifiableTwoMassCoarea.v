(** Federer (1969), 4.3.8 (2), p. 444: the coarea formula 3.2.22 (3)
    applied to the weight ||zeta|| on W, f = F|W:
      int ||zeta(x)|| ap J_n f(x) dH^m x
        = int int ||zeta_y(x)|| dH^(m-n) x dL^n y < oo.

    Proof details supplied (Federer passes over them; they make the
    fibre currents (H^(m-n) restricted f^-1{y}) ^ zeta of 4.3.8 (2)
    have finite mass for L^n almost all y).  The weight ||zeta|| is
    H^m summable (SliceRectifiableTwoMass.v).  The approximate
    Jacobian ap J_n f is H^m almost everywhere bounded on W
    (SliceRectifiableTwoMassGraph.v); hence ||zeta|| ap J_n f <= C ||xi|| H^m
    almost everywhere and the common value of the two integrals is
    real.  The integrands are identified as in
    SliceRectifiableTwoFibreCoarea.v and
    SliceRectifiableTwoMassGraph.v.  Here m = k + n. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  HausdorffMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralAlmostEquality
  MeasureIntegralGraphEquivalence MeasureSubsetIntegral ExteriorGrading
  AlternatingForms AlternatingPairing PairingLinear RealMetricBackground
  SmoothCompactSet LipschitzUP LipschitzBasic NormDifferentialUP
  EuclideanLebesgueDimensions SummableRealFunctionUP SummableRealArithmetic
  SupportedSummableRealExtension PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourceRestriction PartialFunctionExtensionUP
  PartialSourceTotalAgreement PartialZeroExtension PartialDensityProduct
  PartialMappingMultiplicity PartialMetricLipschitz MeasureRestriction
  MeasureApproximateJacobianUP MeasureApproximateJacobian
  ParameterizedIntegral RectifiableSetUP RectifiableCoareaUP
  RectifiableCoareaIntegrands RectifiableCoareaJacobianAlmostBound
  TotalScalarCutoff CurrentLipschitzGlobalPlateau CurrentCoefficientNorms
  CurrentRectifiableFieldUP CurrentRectifiableFieldLocus
  PartialAbsolutePartsGraph PartialExtendedOrderLoci
  MeasureAbsoluteSummability SlicePropertiesDegreeDensity
  SliceRectifiableZeta SliceRectifiableTwoCoarea SliceRectifiableTwoFibre
  SliceRectifiableTwoMass SliceRectifiableTwoMassGraph.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableTwoMassCoarea.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XI:=(inner_metric_space (@euclidean_inner_productP R N)).
Local Notation YI:=(inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Hm:=(@hausdorff_measure R XI (k+n)).
Local Notation Hk:=(@hausdorff_measure R XI k).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable K:smooth_compact_set hNX U.
Variable xi:X->exterior_power X (k+n).
Hypothesis hXi:@is_current_rectifiable_field R h2 N (k+n) U K xi.
Variable F:X->Y.
Hypothesis hF:@is_locally_metric_lipschitz R (real_norm_metric_space hNX)
  (real_norm_metric_space hNY) U F.
Local Notation W:=(current_rectifiable_field_locus xi).
Local Notation HW:=(measure_restrict Hm W).
Local Notation fW:=(partial_function_source_restrict W
  (partial_function_total F)).
Local Notation J:=(slice_rectifiable_jacobian xi F).
Local Notation zeta:=(slice_rectifiable_zeta h2 xi F).
Local Notation ff:=(slice_rectifiable_fibre_field h2 xi F).
Local Notation VN d:=(@current_vector_mass R h2 N d).
Local Notation PV:=(parameterized_integral Hk (fun y=>
  real_total_integrand (fun x=>VN k (ff y x)))).

(** Source for [slice_rectifiable_two_mass_coarea]: "int_(f^-1(E))
    ... ap J_n f(x) dH^m x = int_E int_(f^-1{y}) ... dH^(m-n) x dL^n
    y", Federer 4.3.8 (2), p. 444 (3.2.22 (3), p. 258), for the weight
    ||zeta||: the outer integral of the fibre integrals of ||zeta_y||
    is real.  Supporting lemma (proof detail in the header). *)
Lemma slice_rectifiable_two_mass_coarea:exists Z:set Y,
  F @` W `<=` Z /\ exists b:R,
  is_measure_integral Leb (partial_function_zero_extension 0 Z PV) b%:E.
Proof.
have[Z [_ [hWZ hC]]]:=@slice_rectifiable_two_coarea R h2 N n k U hU K xi hXi
  F hF.
exists Z;split=>//.
have hm:=@hausdorff_measure_is_measure R XI (k+n).
have hW:=@current_rectifiable_locus_measurable R h2 N (k+n) U K xi hXi.
have hV0:=real_seminorm_zero (current_vector_mass_real_norm h2 N k).1.
have hVn d v:0<=VN d v.
  exact:(real_seminorm_nonnegative (current_vector_mass_real_norm h2 N d).1).
pose r0:=fun x=>VN k (zeta x).
have hz x:~W x->zeta x=0.
  move=>hx;case:(eqVneq (zeta x) 0)=>// hz0.
  by case:hx;case:(slice_rectifiable_zeta_nonzero_locus hz0).
have hS:=slice_rectifiable_two_mass_summable hU hXi hF.
have hOut x:~W x->partial_function_graph (real_total_integrand r0) x 0%E.
  by move=>hx;apply/real_total_integrand_graph;rewrite /r0 hz // hV0.
have hFin x t:partial_function_graph (real_total_integrand r0) x t->
    exists s:R,t=s%:E.
  by move/real_total_integrand_graph=><-;exists (r0 x).
have[r [hExt [_ [_ hInt]]]]:=supported_summable_real_extension hm hW hS
  hOut hFin.
have hr x:r x=r0 x.
  have:=hExt x (r0 x)%:E;rewrite real_total_integrand_graph.
  by move=>/(_ erefl)[].
pose g:=partial_function_source_restrict W (real_total_integrand r).
have hDom:partial_function_domain g=W.
  apply/seteqP;split=>x;first by move=>[t [hx _]].
  by move=>hx;exists (r x)%:E;split=>//;apply/real_total_integrand_graph.
have[a [hSrc hFib]]:=rectifiable_coarea_integral_law hC hDom hInt.
have hA:is_measure_integral Hm (real_total_integrand (fun x=>J x*r0 x)) a.
  apply:(measure_integral_almost_equal hm hSrc).
  have hImg:=(measure_almost_everywhere_on_implication _ _ _).1
    (rectifiable_coarea_image_law hC).
  apply:(measure_almost_everywhere_mono hm _ hImg)=>x hx.
  case:(pselect (W x))=>hWx.
  + have[z [d [j [_ [hD [hNorm _]]]]]]:=hx hWx.
    have hJac:has_measure_approximate_jacobian HW (k+n) n fW x j.
      by exists d.
    have hJx:J x=j.
      have hJ':has_measure_approximate_jacobian HW (k+n) n fW x (J x).
        exact:(xgetPex 0 (ex_intro _ j hJac)).
      exact:(partial_function_single_valued
        ((measure_approximate_jacobian_graph _ _ _ _ _ _).2 hJ')
        ((measure_approximate_jacobian_graph _ _ _ _ _ _).2 hJac)).
    exists (r x*j)%:E;split.
      apply/partial_function_zero_extension_graph;left;split=>//.
      apply/partial_density_product_graph;exists (r x)%:E,j%:E;split.
        by split=>//;apply/real_total_integrand_graph.
      split;last by rewrite EFinM.
      by exists j;split=>//;apply/measure_approximate_jacobian_graph.
    apply/real_total_integrand_graph;congr (_%:E).
    by rewrite hr -hJx mulrC.
  + exists 0%E;split.
      by apply/partial_function_zero_extension_graph;right.
    by apply/real_total_integrand_graph;rewrite /r0 hz // hV0 mulr0.
have[C [hC0 hCb]]:=slice_rectifiable_two_jacobian_bound hU hXi hF.
have[b0 hb0]:=current_rectifiable_field_summable hXi.
have hB:is_measure_summable Hm (real_total_integrand (fun x=>
    C*VN (k+n) (xi x))).
  by exists (C*b0);exact:(real_total_integral_scale hm _ hb0).
have hD:measure_almost_everywhere Hm (partial_extended_le_locus
    (partial_extended_function_absolute_value
      (real_total_integrand (fun x=>J x*r0 x)))
    (real_total_integrand (fun x=>C*VN (k+n) (xi x)))).
  apply:(measure_almost_everywhere_mono hm _ hCb)=>x hx.
  exists (`|J x*r0 x|)%:E,(C*VN (k+n) (xi x))%:E;split.
    exists (J x*r0 x)%:E;split;first exact/real_total_integrand_graph.
    by rewrite abse_EFin.
  split;first exact/real_total_integrand_graph.
  rewrite lee_fin.
  case:(eqVneq (zeta x) 0)=>[hz0|hz0].
    by rewrite /r0 hz0 hV0 mulr0 normr0 mulr_ge0 // ltW.
  have[hWx [_ [_ hJ]]]:=slice_rectifiable_zeta_nonzero_locus hz0.
  rewrite /r0 slice_rectifiable_two_mass_zeta // normrM.
  rewrite (ger0_norm (ltW hJ)) (ger0_norm (hVn _ _)).
  exact:(ler_wpM2r (hVn _ _) (hx hWx)).
have[b hb]:=(measure_dominated_summable hm hA.1 hB hD).1.
exists b;rewrite -(measure_integral_unique hA hb).
move:hFib;rewrite /is_measure_subset_integral
  /rectifiable_coarea_fibre_integral addnK slice_degree_hausdorff_lebesgue.
apply:measure_integral_graph_equivalent=>y c.
have hE:partial_function_graph (parameterized_integral Hk (fun z=>
    partial_function_zero_extension 0 (partial_mapping_fibre fW z) g)) y c
    <->partial_function_graph PV y c.
  split=>h.
    apply/(parameterized_integral_specification _ _ y c).
    move/(parameterized_integral_specification _ _ y c):h.
    apply:measure_integral_graph_equivalent=>x t.
    exact:(slice_rectifiable_two_mass_graph y x t hr).
  apply/(parameterized_integral_specification _ _ y c).
  move/(parameterized_integral_specification _ _ y c):h.
  apply:measure_integral_graph_equivalent=>x t.
  by rewrite (slice_rectifiable_two_mass_graph y x t hr).
rewrite !partial_function_zero_extension_graph.
by split=>-[[hZy h]|h];[left;split=>//;apply/hE|right|left;split=>//;
  apply/hE|right].
Qed.

End SliceRectifiableTwoMassCoarea.
