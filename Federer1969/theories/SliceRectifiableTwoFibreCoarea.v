(** Federer (1969), 4.3.8 (2), p. 444: the coarea formula 3.2.22 (3)
    applied to the weight Phi(f(x)) <zeta(x), psi(x)> on W, f = F|W,
    which gives the last two lines of the computation,
      int Phi(f(x)) <zeta(x), psi(x)> ap J_n f(x) dH^m x
        = int Phi(y) int <zeta_y(x), psi(x)> dH^(m-n) x dL^n y,
    for every bounded Baire function Phi on R^n (Federer: Phi = 1_E).

    Proof details supplied.  The weight is H^m summable
    (SliceRectifiableTwoSummable.v), so 3.2.22 (3) applies with the
    target Z of SliceRectifiableTwoCoarea.v.  The source integrand of
    3.2.22 (3) equals the integrand of the left side at the H^m almost
    all points where ap J_n f exists or which lie outside W (the
    3.2.22 (1) clause gives the existence H^m almost everywhere on W).
    The inner integrand on f^-1{y} is Phi(y) <zeta_y, psi>
    (SliceRectifiableTwoFibre.v), and H^n = L^n on R^n (2.10.35).
    The outer integrand is kept as the zero extension off Z of the
    partial function of the inner integrals.  Here m = k + n. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  HausdorffMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralAlmostEquality
  MeasureIntegralGraphEquivalence MeasureSubsetIntegral ExteriorGrading
  AlternatingForms AlternatingPairing PairingLinear RealMetricBackground
  BaireFunctions MetricClosedBalls SmoothCompactSet SmoothTestSpaces
  LipschitzUP NormDifferentialUP CurrentSpaces FlatCurrentsUP
  EuclideanDistributionMeasureContext EuclideanLebesgueDimensions
  MapSliceDefinition SummableRealFunctionUP SupportedSummableRealExtension
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction
  PartialFunctionExtensionUP PartialFunctionPostcomposition
  PartialZeroExtension PartialDensityProduct PartialMappingMultiplicity
  MeasureRestriction MeasureApproximateJacobianUP MeasureApproximateJacobian
  ParameterizedIntegral RectifiableCoareaUP RectifiableCoareaIntegrands
  CurrentRectifiableFieldUP CurrentRectifiableFieldLocus
  CurrentRectifiableSourceUP CurrentRectifiableSimpleDensityFlat
  SlicePropertiesIntegral SlicePropertiesDegreeDensity SliceRectifiableZeta
  SliceRectifiableTwoCoarea SliceRectifiableTwoSummable
  SliceRectifiableTwoFibre.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableTwoFibreCoarea.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation Hm:=(@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R N)) (k+n)).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation ball y r:=(@metric_closed_ball R [the metricType R of YT] y r).
Local Notation chi y r:=(fun z:Y=>if pselect (ball y r z) then 1 else 0:R).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable K:smooth_compact_set hNX U.
Variable xi:X->exterior_power X (k+n).
Hypothesis hXi:@is_current_rectifiable_field R h2 N (k+n) U K xi.
Variable T:@current_space R h2 N U hU (k+n).
Hypothesis hT:@is_current_rectifiable_source R h2 N (k+n) U hU xi T.
Variable F:X->Y.
Hypothesis hF:@is_locally_metric_lipschitz R XT YT U F.
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation tX d psi:=(@current_test_value R h2 N U hU d psi).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation J:=(slice_rectifiable_jacobian xi F).
Local Notation zeta:=(slice_rectifiable_zeta h2 xi F).
Local Notation XI:=(inner_metric_space (@euclidean_inner_productP R N)).
Local Notation Hk:=(@hausdorff_measure R XI k).
Local Notation W:=(current_rectifiable_field_locus xi).
Local Notation HW:=(measure_restrict Hm W).
Local Notation fW:=(partial_function_source_restrict W
  (partial_function_total F)).
Local Notation ff:=(slice_rectifiable_fibre_field h2 xi F).
Local Notation P Phi psi:=(parameterized_integral Hk (fun y=>
  real_total_integrand (fun x=>Phi y*pairing (ff y x) (tX k psi x)))).

(** Source for [slice_rectifiable_two_fibre_coarea]: "int_(f^-1(E))
    <zeta(x), psi(x)> ap J_n f(x) dH^m x = int_E int_(f^-1{y})
    <zeta(x), psi(x)> dH^(m-n) x dL^n y", Federer 4.3.8 (2), p. 444,
    fourth and fifth lines of the computation (3.2.22), for a bounded
    Baire function Phi in place of 1_E.  Supporting lemma (proof
    details in the header). *)
Lemma slice_rectifiable_two_fibre_coarea (psi:DT k):exists Z:set Y,
  F @` W `<=` Z /\ forall Phi:Y->R,is_slice_bounded_baire_function Phi->
  exists a,is_measure_integral Hm (real_total_integrand (fun x=>
    Phi (F x)*(J x*pairing (zeta x) (tX k psi x)))) a /\
  is_measure_integral Leb
    (partial_function_zero_extension 0 Z (P Phi psi)) a.
Proof.
have[Z [_ [hWZ hC]]]:=@slice_rectifiable_two_coarea R h2 N n k U hU K xi hXi
  F hF.
exists Z;split=>// Phi hPhi.
have hm:=@hausdorff_measure_is_measure R XI (k+n).
have hW:=@current_rectifiable_locus_measurable R h2 N (k+n) U K xi hXi.
pose r0:=fun x=>Phi (F x)*pairing (zeta x) (tX k psi x).
have hz x:~W x->zeta x=0.
  move=>hx;case:(eqVneq (zeta x) 0)=>// hz0.
  by case:hx;case:(slice_rectifiable_zeta_nonzero_locus hz0).
have hS:=slice_rectifiable_two_weight_summable hXi hT hF psi hPhi.
have hOut x:~W x->partial_function_graph (real_total_integrand r0) x 0%E.
  move=>hx;apply/real_total_integrand_graph.
  by rewrite /r0 hz // -pairing_leftE linear0 mulr0.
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
exists a;split.
- apply:(measure_integral_almost_equal hm hSrc).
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
    by rewrite hr /r0 /= -hJx -mulrA (mulrC (J x)).
  + exists 0%E;split.
      by apply/partial_function_zero_extension_graph;right.
    apply/real_total_integrand_graph.
    by rewrite hz // -pairing_leftE linear0 !mulr0.
- move:hFib;rewrite /is_measure_subset_integral
    /rectifiable_coarea_fibre_integral addnK slice_degree_hausdorff_lebesgue.
  apply:measure_integral_graph_equivalent=>y c.
  have hE:partial_function_graph (parameterized_integral Hk (fun z=>
      partial_function_zero_extension 0 (partial_mapping_fibre fW z) g)) y c
      <->partial_function_graph (P Phi psi) y c.
    split=>h.
      apply/(parameterized_integral_specification _ _ y c).
      move/(parameterized_integral_specification _ _ y c):h.
      apply:measure_integral_graph_equivalent=>x t.
      exact:(slice_rectifiable_two_fibre_graph y x t hr).
    apply/(parameterized_integral_specification _ _ y c).
    move/(parameterized_integral_specification _ _ y c):h.
    apply:measure_integral_graph_equivalent=>x t.
    by rewrite (slice_rectifiable_two_fibre_graph y x t hr).
  rewrite !partial_function_zero_extension_graph.
  by split=>-[[hZy h]|h];[left;split=>//;apply/hE|right|left;split=>//;
    apply/hE|right].
Qed.

End SliceRectifiableTwoFibreCoarea.
