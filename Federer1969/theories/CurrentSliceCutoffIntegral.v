(** Federer (1969), 4.2.1, printed p. 396, last paragraph: the corollary
      int_a^b M(boundary[X restrict {u>r}]) dL1 r <= Lip(u) ||X|| {a<u<b}
    for a current X of positive degree with compact support and finite
    mass, whenever sup u(spt boundary X) < a < b.  The current X is
    replaced by the normal current T = X contracted alpha; for r >= a the
    plus slice of T is -boundary[X restrict {u>r}], and the strict interval
    estimate for normal currents applies. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal topology num_normedtype lra ring.
From Federer Require Import Hom RealNormUP RealFunctionalNormUP
  RealMetricBackground NormMetric NormDifferentialUP
  NormDifferentialLinear NormDifferentialDirectional NormDifferentialLocalAgreement
  NormBoundedLinearTopology
  NormRegularity NormRegularityOperations NormOpenDomainLaws InnerNorm
  HilbertFormCompactness
  GrassmannAbbreviations
  EuclideanInnerProduct AlternatingForms AlternatingZero AlternatingProduct
  AlternatingPairing AlternatingIsomorphism Bilinear
  ScalarCoefficients ZeroFormScalarProduct FiniteCoordinates CurrentCoefficientNorms
  CurrentCoefficientCompleteness CurrentDomain CurrentSpaces CurrentEvaluation
  CurrentIntegrationCriterion CurrentBoundary CurrentPointEvaluation
  CurrentContraction CurrentDegreeTransport CurrentTestFormProduct
  CurrentSupportAgreement CurrentTestNearSupportAgreement
  SmoothLocalAgreementSeminorm
  CurrentSlicesUP CurrentMeasurableRestriction CurrentMeasurableRestrictionVariation
  CurrentFiniteMassRepresentation SmoothCompactSet NormalisedCurrentSealed
  NormalCurrentsUP CurrentMassSealed
  SmoothFunctionSpaceUP SmoothFunctionSupport SmoothTestSpaces SmoothTestEvaluation
  SmoothCurrentExteriorDerivative
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  MeasureSubsetIntegral MeasureUpperAlmostEquality
  CharacteristicFunctionUP CharacteristicFunctionSealed
  ExtendedRealOrderLimit ExtendedIncreasingLimitSupremum RealScalarOrderLimits
  LebesgueScalarMeasure LipschitzUP LipschitzBasic LipschitzConstant
  MetricLocalLipschitzContinuity
  CurrentSliceMonotoneIntegral CurrentSliceNormal CurrentSliceCutoff.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CurrentSliceCutoffIntegralAlgebra.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation C k:=(@current_space R h2 n U hU k).
Local Notation DT k:=(@current_test_space R h2 n U hU k).
Local Notation E k:=(@current_smooth_space R h2 n U hU k).
Local Notation ev k:=(@current_smooth_value R h2 n U hU k).
Local Notation value k:=(@current_value R h2 n U hU k).
Local Notation tvalue k:=(@current_test_value R h2 n U hU k).
Local Notation tfp k p:=(@current_test_form_product R h2 n k p U hU).
Local Notation P k p:=(@current_contraction R h2 n k p U hU).
Local Notation wedge:=(form_wedge h2 (@scalar_bilinear R)).
Variable u:X->R.
Hypothesis hu:continuous (u:XT->real_line_metric R).
Local Notation A r:=(@current_slice_strict_superlevel R n U u r).

(** Source for [current_slice_cutoff_domain_open]: the domain U of the
    currents is open; in Federer 4.2.1, p. 396, it is R^n. *)
Lemma current_slice_cutoff_domain_open:@open XT U.
Proof.
rewrite openE=>x hx.
exact:((@norm_domain_interior_neighbourhood R X NX hNX U x).1 (hU x hx)).
Qed.

(** Source for [current_slice_cutoff_pointwise_zero_test]: a test whose
    values vanish at every point of U is annihilated by every current.
    This is used for the products with alpha and d alpha on p. 396. *)
Lemma current_slice_cutoff_pointwise_zero_test k (Z:C k) (psi:DT k):
  (forall x,U x->tvalue k psi x=0)->value k Z psi=0.
Proof.
move=>hZero.
apply:(@current_test_disjoint_support_zero R h2 n k U hU Z psi)=>x hx.
exact:(@smooth_support_avoids_open_zero_set R X (A_m X R^o k) NX hNX U
  (DT k) (tvalue k) psi U current_slice_cutoff_domain_open hZero x hx.1).
Qed.

(** Source for [current_slice_cutoff_restriction_agreement]: if alpha=1 on
    {u>=a} and r>=a, then (X contracted alpha) restricted to {u>r} equals
    X restricted to {u>r}, as used in the identity
    -boundary[T restrict {u>r}] = -boundary[X restrict {u>r}] on p. 396.
    Both restrictions are limits of the contractions by the same smooth
    approximants of the characteristic function of {u>r}. *)
Theorem current_slice_cutoff_restriction_agreement (X0:C m.+1)
    (hX:@is_integration_representable_current R h2 n m.+1 U hU X0)
    (alpha:E 0%N)
    (hT:@is_integration_representable_current R h2 n m.+1 U hU
      (P 0%N m.+1 alpha X0))
    (a r:R):
  a<=r->
  (forall x,U x->a<=u x->ev 0%N alpha x=@zero_form R X R^o 1)->
  forall (hAT:measure_measurable
      (@NormalisedCurrent.measure R h2 n m.+1 U hU (P 0%N m.+1 alpha X0) hT) (A r))
    (hAX:measure_measurable
      (@NormalisedCurrent.measure R h2 n m.+1 U hU X0 hX) (A r)),
  @current_measurable_restriction R h2 n m.+1 U hU (P 0%N m.+1 alpha X0) hT
    (A r) hAT=
  @current_measurable_restriction R h2 n m.+1 U hU X0 hX (A r) hAX.
Proof.
move=>har hOne hAT hAX.
have [f [hf [hBounds [hBelow hConvergence]]]]:=
  current_slice_superlevel_approximants_exists hU hu r.
have [g [hg hLimitT]]:=current_slice_smooth_coefficient_restriction_limit
  hAT hf hBounds hConvergence.
have [g' [hg' hLimitX]]:=current_slice_smooth_coefficient_restriction_limit
  hAX hf hBounds hConvergence.
apply:current_values_extensional=>psi.
have hSequence:(fun j=>(value m.+1 (P 0%N m.+1 (g j) (P 0%N m.+1 alpha X0)) psi)%:E)=
    (fun j=>(value m.+1 (P 0%N m.+1 (g' j) X0) psi)%:E).
  apply:funext=>j;congr EFin.
  have hLeft:value m.+1 (P 0%N m.+1 (g j) (P 0%N m.+1 alpha X0)) psi=
      value (0+(0+m.+1))%N X0 (tfp 0%N (0+m.+1)%N alpha (tfp 0%N m.+1 (g j) psi)).
    rewrite (@current_contraction_evaluation R h2 n 0%N m.+1 U hU (g j)
      (P 0%N m.+1 alpha X0) psi).
    exact:(@current_contraction_evaluation R h2 n 0%N (0+m.+1)%N U hU alpha X0
      (tfp 0%N m.+1 (g j) psi)).
  have hRight:value m.+1 (P 0%N m.+1 (g' j) X0) psi=
      value (0+m.+1)%N X0 (tfp 0%N m.+1 (g' j) psi).
    exact:(@current_contraction_evaluation R h2 n 0%N m.+1 U hU (g' j) X0 psi).
  rewrite hLeft hRight.
  have hValues:forall x,U x->
      tvalue (0+(0+m.+1))%N (tfp 0%N (0+m.+1)%N alpha (tfp 0%N m.+1 (g j) psi)) x=
      tvalue (0+m.+1)%N (tfp 0%N m.+1 (g' j) psi) x.
    move=>x hx.
    rewrite (@current_test_form_product_values R h2 n 0%N (0+m.+1)%N U hU alpha
      (tfp 0%N m.+1 (g j) psi) x hx).
    rewrite (@current_test_form_product_values R h2 n 0%N m.+1 U hU (g j) psi x hx).
    rewrite (@current_test_form_product_values R h2 n 0%N m.+1 U hU (g' j) psi x hx).
    rewrite (hg j x hx) (hg' j x hx).
    rewrite !original_zero_form_wedge_scalar.
    case:(leP (u x) r)=>hux.
    - rewrite (hBelow j x hux) !scale0r.
      exact:(bil0r (@form_wedge_bilinear R h2 X R^o _ (@scalar_bilinear R) 0%N
        (0+m.+1)%N) _).
    - rewrite (hOne x hx (le_trans har (ltW hux))) original_zero_form_wedge_scalar.
      exact:(scale1r _).
  exact:(@current_test_near_support_values_equal R h2 n m.+1 U hU X0
    (tfp 0%N (0+m.+1)%N alpha (tfp 0%N m.+1 (g j) psi))
    (tfp 0%N m.+1 (g' j) psi) U current_slice_cutoff_domain_open
    (fun x hx=>hx.1) hValues).
have hT':=hLimitT psi.
have hX':=hLimitX psi.
rewrite hSequence in hT'.
exact:(EFin_inj (extended_order_limit_unique hT' hX')).
Qed.

(** Source for [current_slice_cutoff_boundary_restriction_zero]: if
    S=-(Y contracted beta) and beta=0 on {u>d}, then S restricted to {u>r}
    vanishes for r>=d.  For S=boundary T=-(X contracted d alpha) this is
    (boundary T) restrict {u>r}=0, the first half of the identity
    <T,u,r+> = -boundary[T restrict {u>r}] on p. 396. *)
Theorem current_slice_cutoff_boundary_restriction_zero (S:C m)
    (hS:@is_integration_representable_current R h2 n m U hU S)
    (beta:E 1%N) (Y0:C (1+m)%N) (d r:R):
  S=-P 1%N m beta Y0->d<=r->
  (forall x,U x->d<u x->ev 1%N beta x=0)->
  forall hA:measure_measurable
      (@NormalisedCurrent.measure R h2 n m U hU S hS) (A r),
  @current_measurable_restriction R h2 n m U hU S hS (A r) hA=0.
Proof.
move=>hFormula hdr hBeta hA.
have [f [hf [hBounds [hBelow hConvergence]]]]:=
  current_slice_superlevel_approximants_exists hU hu r.
have [g [hg hLimit]]:=current_slice_smooth_coefficient_restriction_limit
  hA hf hBounds hConvergence.
apply:current_values_extensional=>psi.
have hSequence:(fun j=>(value m (P 0%N m (g j) S) psi)%:E)=(fun _=>0%:E).
  apply:funext=>j;congr EFin.
  rewrite (@current_contraction_evaluation R h2 n 0%N m U hU (g j) S psi).
  have hZero:value (1+m)%N Y0 (tfp 1%N m beta (tfp 0%N m (g j) psi))=0.
    apply:current_slice_cutoff_pointwise_zero_test=>x hx.
    rewrite (@current_test_form_product_values R h2 n 1%N m U hU beta
      (tfp 0%N m (g j) psi) x hx).
    rewrite (@current_test_form_product_values R h2 n 0%N m U hU (g j) psi x hx).
    rewrite (hg j x hx) original_zero_form_wedge_scalar.
    case:(leP (u x) r)=>hux.
    - rewrite (hBelow j x hux) scale0r.
      exact:(bil0r (@form_wedge_bilinear R h2 X R^o _ (@scalar_bilinear R) 1%N m) _).
    - rewrite (hBeta x hx (le_lt_trans hdr hux)).
      exact:(bil0l (@form_wedge_bilinear R h2 X R^o _ (@scalar_bilinear R) 1%N m) _).
  have hContraction:value m (P 1%N m beta Y0) (tfp 0%N m (g j) psi)=0.
    rewrite (@current_contraction_evaluation R h2 n 1%N m U hU beta Y0
      (tfp 0%N m (g j) psi)).
    exact:hZero.
  have hNegation (F:Hom (DT m) R^o):(-F) (tfp 0%N m (g j) psi)=
      -F (tfp 0%N m (g j) psi).
    by rewrite -[-F]scaleN1r hom_scaleE scaleN1r.
  rewrite hFormula linearN hNegation.
  by rewrite hContraction oppr0.
have hLimitPsi:=hLimit psi.
rewrite hSequence in hLimitPsi.
have hValue:=EFin_inj (extended_order_limit_unique hLimitPsi
  (@real_constant_order_limit R 0)).
rewrite linear0 hom_zeroE.
exact:hValue.
Qed.

End CurrentSliceCutoffIntegralAlgebra.

Section CurrentSliceCutoffSupremumGap.
Variable R:realType.
Variable Y:Type.
Variable u:Y->R.

(** Source for [current_slice_cutoff_supremum_gap]: the hypothesis
    sup u(spt boundary X) < a on p. 396 yields a real level p<a strictly
    above every value of u on spt boundary X; the empty support gives the
    supremum -infinity. *)
Lemma current_slice_cutoff_supremum_gap (B:set Y) (a:R):
  (ereal_sup [set (u x)%:E | x in B] < a%:E)%E->
  exists p:R,p<a /\ forall x,B x->u x<p.
Proof.
move=>hSup.
have hUpper x:B x->((u x)%:E<=ereal_sup [set (u x)%:E | x in B])%E.
  by move=>hx;apply:ereal_sup_ubound;exists x.
move:hUpper hSup;case:(ereal_sup _)=>[q| |] hUpper hSup.
- have hqa:q<a by rewrite lte_fin in hSup.
  exists ((q+a)/2);split;first lra.
  move=>x hx;have:=hUpper x hx;rewrite lee_fin=>hxq;lra.
- by rewrite ltNge leey in hSup.
- exists (a-1);split;first lra.
  move=>x hx;have:=hUpper x hx;by rewrite leeNy_eq.
Qed.

End CurrentSliceCutoffSupremumGap.

Section CurrentSliceCutoffIntegralEstimate.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation UT:=(current_domain R n U).
Local Notation C k:=(@current_space R h2 n U hU k).
Local Notation spt k:=(@current_support R h2 n U hU k).
Local Notation bd k:=(@current_boundary R h2 n k U hU).
Local Notation P k p:=(@current_contraction R h2 n k p U hU).
Local Notation M k:=(@CurrentMass.value R h2 n k U hU).
Local Notation L1:=(@lebesgue_scalar_measure R).
Local Notation NM S hS:=(@NormalisedCurrent.measure R h2 n m.+1 U hU S hS).
Variable u:X->R.
Hypothesis hLip:@is_metric_lipschitz R XT (real_line_metric R) setT u.
Let hu:continuous (u:XT->real_line_metric R):=
  metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip).
Local Notation L:=(metric_lipschitz_constant hLip).
Local Notation A r:=(@current_slice_strict_superlevel R n U u r).

(** Source for [current_slice_cutoff_mass_integral]: the corollary in the
    last paragraph of Federer 4.2.1, p. 396,
      int_a^b M(boundary[X restrict {x:u(x)>r}]) dL1 r
        <= Lip(u) ||X|| {x:a<u(x)<b}
    whenever X has degree m+1>=1, spt X is compact, M(X)<infinity and
    sup u(spt boundary X) < a.  The currents live on an open set U of R^n
    (Federer takes U=R^n); ||X|| is the variation measure of the
    integration representation that exists because M(X)<infinity (4.1.7).
    The integral is the Lebesgue upper integral over the open interval
    ]a,b[: measurability of r |-> M(boundary[X restrict {u>r}]) is not
    proved, and the upper integral dominates the integral whenever the
    latter exists.  This is the same integral as in the slice estimate
    [current_slice_plus_open_interval_upper_integral].  The condition a<b
    is not needed: the interval is empty otherwise.
    Proof as on p. 396: alpha is chosen with alpha=1 and d alpha=0 near
    {u>=a} and spt alpha disjoint from spt boundary X; T=X contracted alpha
    is normal, <T,u,r+> = -boundary[X restrict {u>r}] for r>=a, and
    ||T|| = ||X|| on {u>a}. *)
Theorem current_slice_cutoff_mass_integral (X0:C m.+1)
    (hMass:(M m.+1 X0< +oo)%E):
  compact [set x:XT|spt m.+1 X0 x]->
  forall a b:R,
  (ereal_sup [set (u x)%:E | x in [set x|spt m (bd m X0) x]]<a%:E)%E->
  (measure_subset_upper_integral L1 `]a,b[
    (partial_function_total (fun r=>M m (bd m
      (@current_measurable_restriction R h2 n m.+1 U hU X0
        (current_finite_mass_representation hMass) (A r)
        (current_slice_strict_superlevel_measurable hu
          (current_finite_mass_representation hMass) r)))))<=
  L%:E*NM X0 (current_finite_mass_representation hMass)
    (current_slice_monotone_between (fun x:UT=>u (set_val x)) a b))%E.
Proof.
move=>hCompact a b hSup.
pose hX:=current_finite_mass_representation hMass.
have hL1:=lebesgue_scalar_is_measure R.
have [p [hpa hp]]:=current_slice_cutoff_supremum_gap hSup.
have [alpha [c [d [hpc [hcd [hda [hSupport [hOne hDerivative]]]]]]]]:=
  @current_slice_cutoff_alpha_exists R h2 n U hU u hu
    [set x|spt m (bd m X0) x] p a hpa hp.
pose K:=@Build_smooth_compact_set R X NX hNX U (spt m.+1 X0)
  (fun x hx=>hx.1) hCompact.
have hAway:forall x,spt m (bd m X0) x->u x<c.
  by move=>x hx;exact:(lt_trans (hp x hx) hpc).
have hDisjoint:forall x,spt m (bd m X0) x->
    ~smooth_function_support hNX U (@current_smooth_value R h2 n U hU 0%N) alpha x.
  move=>x hx.
  exact:(current_slice_cutoff_alpha_boundary_disjoint hAway hSupport hx).
pose T:=P 0%N m.+1 alpha X0.
have hNT:@is_normal_current R h2 n U hU m.+1 T.
  exact:(@current_slice_cutoff_normal_from_boundary_support R h2 n m U hU X0 hX
    alpha K (fun x hx=>hx) hDisjoint).
have hFormula:=current_slice_cutoff_boundary_formula hAway hSupport.
have hSlice r:a<=r->
    @current_slice_plus R h2 n m U hU u hu T hNT.1.1 hNT.1.2 r=
    -bd m (@current_measurable_restriction R h2 n m.+1 U hU X0 hX (A r)
      (current_slice_strict_superlevel_measurable hu hX r)).
  move=>har.
  have hdr:d<=r by exact:(ltW (lt_le_trans hda har)).
  have hZero:=@current_slice_cutoff_boundary_restriction_zero R h2 n m U hU u hu
    (bd m T) hNT.1.2 _ _ d r hFormula hdr hDerivative
    (current_slice_strict_superlevel_measurable hu hNT.1.2 r).
  have hAgree:=@current_slice_cutoff_restriction_agreement R h2 n m U hU u hu
    X0 hX alpha hNT.1.1 a r har hOne
    (current_slice_strict_superlevel_measurable hu hNT.1.1 r)
    (current_slice_strict_superlevel_measurable hu hX r).
  rewrite /current_slice_plus hZero sub0r.
  by rewrite hAgree.
have hIntegral:
    measure_subset_upper_integral L1 `]a,b[
      (partial_function_total (fun r=>M m (bd m
        (@current_measurable_restriction R h2 n m.+1 U hU X0 hX (A r)
          (current_slice_strict_superlevel_measurable hu hX r)))))=
    measure_subset_upper_integral L1 `]a,b[
      (partial_function_total (fun r=>M m
        (@current_slice_plus R h2 n m U hU u hu T hNT.1.1 hNT.1.2 r))).
  rewrite /measure_subset_upper_integral.
  apply:(measure_upper_integral_almost_equal hL1).
  apply:(@measure_almost_everywhere_mono R (real_line_metric R) _ hL1 _ _ _
    (measure_almost_everywhere_true hL1))=>r _.
  case:(pselect (`]a,b[ r))=>hr.
  - have har:a<=r.
      by move:hr;rewrite /= in_itv /==>/andP [har _];exact:ltW.
    exists (M m (@current_slice_plus R h2 n m U hU u hu T hNT.1.1 hNT.1.2 r)).
    split;apply/partial_function_zero_extension_graph;left;split=>//.
    by rewrite /= (hSlice r har) current_slice_cutoff_mass_negate.
  - exists 0%E;split;apply/partial_function_zero_extension_graph;right;by split.
pose B:=current_slice_monotone_between (fun x:UT=>u (set_val x)) a b.
have hSet:A a `&` B=B.
  apply/seteqP;split=>x;first by case.
  move=>hx;split=>//.
  by move:hx;rewrite /B /current_slice_monotone_between /==>/andP [].
pose hAT:=current_slice_strict_superlevel_measurable hu hNT.1.1 a.
pose hAX:=current_slice_strict_superlevel_measurable hu hX a.
have hAgree:=@current_slice_cutoff_restriction_agreement R h2 n m U hU u hu
  X0 hX alpha hNT.1.1 a a (lexx a) hOne hAT hAX.
pose hS1:=@current_measurable_restriction_representable R h2 n m.+1 U hU T
  hNT.1.1 (A a) hAT.
pose hS2:=@current_measurable_restriction_representable R h2 n m.+1 U hU X0
  hX (A a) hAX.
have hVT:=@current_measurable_restriction_variation R h2 n m.+1 U hU T
  hNT.1.1 (A a) hAT hS1.
have hVX:=@current_measurable_restriction_variation R h2 n m.+1 U hU X0
  hX (A a) hAX hS2.
have hEqualMeasure (S1 S2:C m.+1) (e:S1=S2) h h':NM S1 h=NM S2 h'.
  by move:h h';rewrite e=>h h';rewrite (Prop_irrelevance h h').
have hT:NM T hNT.1.1 B=NM _ hS1 B.
  by rewrite hVT /measure_restrict hSet.
have hXB:NM X0 hX B=NM _ hS2 B.
  by rewrite hVX /measure_restrict hSet.
have hMeasure:NM T hNT.1.1 B=NM X0 hX B.
  by rewrite hT hXB (hEqualMeasure _ _ hAgree hS1 hS2).
rewrite hIntegral.
have hEstimate:=@current_slice_plus_open_interval_upper_integral R h2 n m U hU
  u hLip T hNT a b.
rewrite -hMeasure.
exact:hEstimate.
Qed.

End CurrentSliceCutoffIntegralEstimate.
