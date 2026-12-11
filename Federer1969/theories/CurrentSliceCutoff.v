(** Federer (1969), 4.2.1, printed p. 396: local algebra for the final
    superlevel-cutoff corollary.  The smooth separator is not required to
    have compact support; compact support is needed only for the contracted
    current, and follows from that of the original current. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype lra ring.
From Federer Require Import Hom RealNormUP RealFunctionalNormUP
  RealMetricBackground NormMetric NormDifferentialUP
  NormDifferentialLinear NormDifferentialDirectional NormDifferentialLocalAgreement
  NormBoundedLinearTopology
  NormRegularity NormRegularityOperations NormOpenDomainLaws InnerNorm
  HilbertFormCompactness
  GrassmannAbbreviations
  EuclideanInnerProduct AlternatingForms AlternatingZero AlternatingProduct
  AlternatingPairing AlternatingIsomorphism
  ScalarCoefficients ZeroFormScalarProduct FiniteCoordinates CurrentCoefficientNorms
  CurrentCoefficientCompleteness CurrentDomain CurrentSpaces CurrentEvaluation CurrentIntegrationCriterion
  CurrentBoundary
  CurrentScalarTestMaps CurrentZeroCovectorMaps Distributions
  CurrentContraction CurrentDegreeTransport CurrentTestFormProduct
  CurrentProductLeftSupport
  CurrentScalarPlateau CurrentMeasurableSmoothAgreement CurrentMeasurableProducts
  CurrentSupportAgreement CurrentSupportGeometry CurrentContractionSupport
  CurrentScalarSupportPlateau CurrentScalarBoundaryContraction
  CurrentSlicesUP CurrentMeasurableRestriction CurrentRestrictionAlmostSets
  CurrentRadonSupport CurrentRepresentableLinear CurrentRepresentableSmoothProducts
  CurrentRepresentableDegreeTransport SmoothCompactSet NormalisedCurrentSealed
  DistributionVariationDomain
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  NormalCurrentsUP NormalCurrentSmoothContraction NormalCurrentBoundary
  CurrentMassSealed CurrentMassBasic CurrentMassRepresentation
  CurrentFiniteMassRepresentation CurrentFiniteMassNegation NormalCurrentFiniteMass
  SmoothFunctionSpaceUP SmoothFunctionSupport SmoothFunctionDerivativesUP
  SmoothTestSpaces SmoothTestEvaluation SmoothTargetOperatorSealed
  SmoothCurrentExteriorDerivative ExteriorDifferentialUP ExteriorDifferentialSealed
  SmoothClosedOpenSeparation MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureLpNorm
  CharacteristicFunctionUP CharacteristicFunctionSealed RealSubsetCharacteristicIntegral
  CharacteristicRadonLocalIntegral MeasureBoundedActionLimit
  CompactContinuousVectorMeasurable RadonCompactScalarIntegral
  DistributionSubspaceTestValues TotalVectorNormIntegrability MeasureLoneNormIntegral
  PartialAbsolutePartsGraph PartialExtendedOrderLoci PartialDominatedConvergence
  ExtendedRealOrderLimit
  RealErrorOrderLimit RealScalarOrderLimits ReciprocalSequenceLimits
  StieltjesIntegral
  ScalarUnitCutoffUP ScalarUnitCutoffSealed ScalarUnitCutoffSmooth
  ContinuousMultilinearSealed
  CurrentMultivectorDual CurrentDualNorm ContinuousDualNorm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CurrentSliceSmoothScalar.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation E0:=(@current_smooth_space R h2 n U hU 0%N).
Local Notation ev0:=(@current_smooth_value R h2 n U hU 0%N).

(** Source for [current_slice_smooth_scalar_realisation]: the smooth scalar
    alpha selected on p. 396 is realised as an actual original zero-form.
    The supporting zero-coefficient identification comes from 4.1.7, p. 355. *)
Theorem current_slice_smooth_scalar_realisation (f:X->R):
  norm_class_all_orders hNX (@scalar_absolute_value_norm R) U f->
  exists alpha:E0,forall x,U x->ev0 alpha x=@zero_form R X R^o (f x).
Proof.
move=>hf.
pose F:=@distribution_smooth_space R X R^o NX (fun t:R^o=>`|t|)
  hNX (@scalar_absolute_value_norm R) U hU.
pose fv:=@distribution_smooth_value R X R^o NX (fun t:R^o=>`|t|)
  hNX (@scalar_absolute_value_norm R) U hU.
pose hF:=@distribution_smooth_laws R X R^o NX (fun t:R^o=>`|t|)
  hNX (@scalar_absolute_value_norm R) U hU.
pose hE:=@current_smooth_space_laws R h2 n U hU 0%N.
have [g hg]:=smooth_function_evaluation_surjective hF hf.
pose P:=@SmoothTargetOperator.operator R X R^o (A_m X R^o 0%N)
  NX (fun t:R^o=>`|t|) (@current_form_comass R h2 n 0%N)
  hNX (@scalar_absolute_value_norm R) (@current_form_comass_real_norm R h2 n 0%N)
  U F E0 fv ev0 hF hE (@current_scalar_zero_form R n)
  (@current_scalar_zero_form_bounded R h2 n).
exists (P g)=>x hx.
change (ev0 (P g) x=@zero_form R X R^o (f x)).
rewrite (@SmoothTargetOperator.laws R X R^o (A_m X R^o 0%N)
  NX (fun t:R^o=>`|t|) (@current_form_comass R h2 n 0%N)
  hNX (@scalar_absolute_value_norm R) (@current_form_comass_real_norm R h2 n 0%N)
  U F E0 fv ev0 hF hE (@current_scalar_zero_form R n)
  (@current_scalar_zero_form_bounded R h2 n) g x hx).
change (@zero_form R X R^o (fv g x)=@zero_form R X R^o (f x)).
exact:(congr1 (@zero_form R X R^o) (hg x hx)).
Qed.

(** Source for [current_slice_smooth_scalar_local_constant]: on an open
    plateau the exterior derivative of an original smooth scalar is zero.
    This supplies the condition d alpha=0 on {u>=a} on p. 396. *)
Theorem current_slice_smooth_scalar_local_constant (alpha:E0)
    (W:set X) (c:A_m X R^o 0%N):
  @open XT W->W `<=` U->(forall x,W x->ev0 alpha x=c)->
  forall x,W x->@current_smooth_value R h2 n U hU 1%N
    (@smooth_current_exterior_derivative R h2 n 0%N U hU alpha) x=0.
Proof.
move=>hW hWU hConstant x hx.
have hInterior:norm_domain_interior NX W x.
  apply:(@norm_domain_interior_neighbourhood R X NX hNX W x).2.
  rewrite openE in hW;exact:hW x hx.
have [r [hr hInside]]:=hInterior.
have hConst:=@norm_differential_constant R X (A_m X R^o 0%N) NX
  (@current_form_comass R h2 n 0%N) hNX (@current_form_comass_real_norm R h2 n 0%N)
  U x c (hU x (hWU x hx)).
have hZero:=@norm_differential_local_agreement R X (A_m X R^o 0%N) NX
  (@current_form_comass R h2 n 0%N) hNX U U (fun _=>c)
  (ev0 alpha) x 0 r hr (fun h hh=>iff_refl _)
  (fun h hh _=>esym (hConstant (x+h) (hInside h hh))) hConst.
have [L [hL hD]]:=@smooth_current_exterior_derivative_actual R h2 n 0%N U hU
  alpha x (hWU x hx).
have hSame:=norm_differential_unique hNX (@current_form_comass_real_norm R h2 n 0%N) hL hZero.
rewrite hSame in hD.
have hValue:=exterior_differential_value_unique hD
  (@ExteriorDifferential.laws R h2 n R^o 0%N 0).
rewrite hValue.
exact:(linear0 (@exterior_differential_map R h2 n R^o 0%N)).
Qed.

(** Source for [current_slice_smooth_scalar_support_below]: if a smooth
    scalar vanishes below c, its support lies in {u>=c}.  The closed level
    set carries the topological support, not merely the pointwise zero set. *)
Theorem current_slice_smooth_scalar_support_below (alpha:E0) (u:X->R) (c:R):
  continuous (u:XT->real_line_metric R)->
  (forall x,U x->u x<c->ev0 alpha x=0)->
  smooth_function_support hNX U ev0 alpha `<=` [set x|c<=u x].
Proof.
move=>hu hZero.
pose C:set XT:=[set x|c<=u x].
have hC:closed C.
  exact:((@continuous_closedP XT (real_line_metric R) _).1 hu _ (@closed_ge R c)).
move=>x [hxU hxClosure].
have hSubset:[set y:XT|ev0 alpha y<>0] `<=` C.
  move=>y hy.
  case:(pselect (C y))=>// hyC;exfalso;apply:hy.
  case:(pselect (U y))=>hyU.
  - apply:hZero=>//.
    rewrite /C in hyC.
    rewrite ltNge;apply/negP;exact:hyC.
  - exact:(smooth_function_evaluation_outside
      (@current_smooth_space_laws R h2 n U hU 0%N) alpha hyU).
change (C x).
have hIn:=@closureS XT [set y:XT|ev0 alpha y<>0] C hSubset x hxClosure.
by rewrite -((closure_id C).1 hC) in hIn.
Qed.

End CurrentSliceSmoothScalar.

Section CurrentSliceRestrictionLimit.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation UT:=(current_domain R n U).
Local Notation C:=(@current_space R h2 n U hU m).
Local Notation E0:=(@current_smooth_space R h2 n U hU 0%N).
Local Notation DT:=(@current_test_space R h2 n U hU m).

(** Source for [current_slice_test_norm_summable]: the fixed test in the
    superlevel approximation on p. 396 has a finite norm integral against
    any current variation.  This is the compact-test L1 law of 4.1.5(2),
    p. 350; total finiteness of the variation is not required. *)
Theorem current_slice_test_norm_summable (T:C)
    (hT:@is_integration_representable_current R h2 n m U hU T) (psi:DT):
  exists c:R,is_measure_integral (@NormalisedCurrent.measure R h2 n m U hU T hT)
    (real_total_integrand (fun x:UT=>@current_form_comass R h2 n m
      (@current_test_value R h2 n U hU m psi (set_val x)))) c%:E.
Proof.
pose Y:=A_m X R^o m.
pose NY:=@current_form_comass R h2 n m.
pose hNY:=@current_form_comass_real_norm R h2 n m.
pose mu:=@NormalisedCurrent.measure R h2 n m U hU T hT.
pose hBase:=normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m U hU T hT).
pose hm:=distribution_representation_measure hBase.
pose hr:=distribution_representation_radon hBase.
pose F:=@radon_positive_compact_integral R UT mu hm hr.
have hF:=@radon_positive_compact_integral_laws R UT mu hm hr.
pose hE:=@current_smooth_space_laws R h2 n U hU m.
pose value:=@distribution_domain_values R (real_norm_metric_space hNX) U Y
  DT (smooth_test_values_hom hE).
have hTest:=@smooth_test_original_continuous_field R X Y NX NY hNX hNY U
  (@current_smooth_space R h2 n U hU m) (@current_smooth_value R h2 n U hU m) hE psi.
have hLone:=@compact_continuous_vector_lone_member R UT Y NY hNY
  (@current_form_separable R h2 n m) mu hm hr F hF (value psi) hTest.
pose norm1:=(measure_lp_norm mu NY 1%R
  (partial_function_total (fun z:UT=>value psi z))).
have hFinite:(norm1 \is a fin_num)%E.
  rewrite (ge0_fin_numE (@measure_lp_norm_nonnegative R UT Y NY hNY mu 1%R
    (partial_function_total (fun z:UT=>value psi z)) hm hLone.1 hLone.2.1.1)).
  exact:hLone.2.2.1.
pose c:=fine norm1.
have hNorm:=@measure_lone_norm_integral R UT Y NY hNY mu hm
  (partial_function_total (fun z:UT=>value psi z)) hLone.
have hValue:norm1=c%:E by rewrite /c fineK.
rewrite /norm1 in hValue.
rewrite hValue in hNorm.
exists c.
apply:(@measure_integral_graph_equivalent R UT mu _ _ c%:E _ hNorm)=>x z.
exact:(@total_vector_norm_power_one_graph R UT Y NY hNY (value psi) x z).
Qed.

(** Source for [current_slice_smooth_coefficient_restriction_limit]: a
    bounded smooth sequence converging pointwise to the characteristic of A
    yields the original measurable restriction by dominated convergence.
    This supports the high-level cutoff identities on p. 396. *)
Theorem current_slice_smooth_coefficient_restriction_limit (T:C)
    (hT:@is_integration_representable_current R h2 n m U hU T)
    (A:set UT) (hA:measure_measurable (@NormalisedCurrent.measure R h2 n m U hU T hT) A)
    (f:nat->X->R):
  (forall j,norm_class_all_orders hNX (@scalar_absolute_value_norm R) U (f j))->
  (forall j x,0<=f j x<=1)->
  (forall x:UT,forall e:R,0<e->exists N:nat,forall j,(N<=j)%N->
    `|f j (set_val x)-@CharacteristicFunction.value R UT A x|<e)->
  exists gamma:nat->E0,
    (forall j x,U x->@current_smooth_value R h2 n U hU 0%N (gamma j) x=
      @zero_form R X R^o (f j x)) /\
    forall psi:DT,extended_order_limit
      (fun j=>(@current_value R h2 n U hU m
        (@current_contraction R h2 n 0%N m U hU (gamma j) T) psi)%:E)
      ((@current_value R h2 n U hU m
        (@current_measurable_restriction R h2 n m U hU T hT A hA) psi)%:E).
Proof.
move=>hSmooth hBounds hPointwise.
pose gamma (j:nat):E0:=projT1 (cid (current_slice_smooth_scalar_realisation h2 hU (hSmooth j))).
have hGamma j x (hx:U x):@current_smooth_value R h2 n U hU 0%N (gamma j) x=
    @zero_form R X R^o (f j x).
  exact:(projT2 (cid (current_slice_smooth_scalar_realisation h2 hU (hSmooth j))) x hx).
exists gamma;split=>//.
pose mu:=@NormalisedCurrent.measure R h2 n m U hU T hT.
pose eta:=@NormalisedCurrent.auxiliary_density R h2 n m U hU T hT.
pose hNormal:=@NormalisedCurrent.laws R h2 n m U hU T hT.
pose hBase:=normalised_distribution_representation_laws hNormal.
pose hm:=distribution_representation_measure hBase.
pose chi:=@CharacteristicFunction.value R UT A.
have hChi:=@CharacteristicFunction.laws R UT A.
move=>psi.
pose G:=fun x:UT=>pairing (eta x) (@current_test_value R h2 n U hU m psi (set_val x)).
pose F:=fun j x=>f j (set_val x)*G x.
pose H:=fun x:UT=>@current_form_comass R h2 n m
  (@current_test_value R h2 n U hU m psi (set_val x)).
have hPair x:`|G x|<=H x.
  have hUnit:=normalised_distribution_density_unit_bound hNormal x.
  have hBound:=real_functional_norm_bound
    (@current_mass_pairing_norm R h2 n m (eta x))
    (@current_test_value R h2 n U hU m psi (set_val x)).
  have hFactor:@current_vector_mass R h2 n m (eta x)*H x<=H x.
    have hNonnegative:0<=H x:=real_seminorm_nonnegative
      (@current_form_comass_real_norm R h2 n m).1
      (@current_test_value R h2 n U hU m psi (set_val x)).
    have hMultiplied:=ler_wpM2r hNonnegative hUnit.
    by rewrite mul1r in hMultiplied.
  exact:le_trans hBound hFactor.
have [c hHNorm]:=current_slice_test_norm_summable hT psi.
have hH:is_measure_summable mu (real_total_integrand H).
  exists c;exact:hHNorm.
have hAction j:is_measure_integral mu (real_total_integrand (F j))
    (@current_value R h2 n U hU m
      (@current_contraction R h2 n 0%N m U hU (gamma j) T) psi)%:E.
  have hAgree:=@current_measurable_contraction_smooth_agreement R h2 n 0%N m U hU T hT (gamma j).
  have hValue:=@current_measurable_contraction_action R h2 n 0%N m U hU T hT
    (fun x:UT=>@current_smooth_value R h2 n U hU 0%N (gamma j) (set_val x))
    (@current_smooth_form_variation_summable R h2 n 0%N m U hU T hT (gamma j)) psi.
  rewrite hAgree in hValue.
  have hPoint:(fun x:UT=>pairing (eta x)
      (form_wedge h2 (@scalar_bilinear R)
        (@current_smooth_value R h2 n U hU 0%N (gamma j) (set_val x))
        (@current_test_value R h2 n U hU m psi (set_val x))))=F j.
    apply:funext=>x.
    rewrite /F (hGamma j (set_val x) (set_valP x)) original_zero_form_wedge_scalar
      /G /pairing linearZ hom_scaleE;by [].
  by rewrite hPoint in hValue.
pose hSubset:=@current_measurable_restriction_action R h2 n m U hU T hT A hA psi.
have hIntegral:=(@real_subset_characteristic_integral R UT mu A chi G _ hChi).1 hSubset.
have hDom j:measure_almost_everywhere mu
    (partial_extended_le_locus (partial_extended_function_absolute_value
      (real_total_integrand (F j))) (real_total_integrand H)).
  apply:(@measure_almost_everywhere_mono R UT mu hm setT _ _
    (measure_almost_everywhere_true hm))=>x _.
  exists (`|F j x|)%:E,(H x)%:E;split.
  + exists (F j x)%:E;split;first exact:((real_total_integrand_graph _ _ _).2 erefl).
    by rewrite abse_EFin.
  + split;first exact:((real_total_integrand_graph _ _ _).2 erefl).
    rewrite lee_fin /F normrM.
    have hNonnegative:0<=f j (set_val x) by
      move:(hBounds j (set_val x))=>/andP [hNonnegative _].
    have hUpper:f j (set_val x)<=1 by
      move:(hBounds j (set_val x))=>/andP [_ hUpper].
    have hAbs:`|f j (set_val x)|<=1 by
      rewrite (ger0_norm hNonnegative);exact:hUpper.
    have hProduct:=ler_wpM2r (normr_ge0 (G x)) hAbs.
    rewrite mul1r in hProduct.
    exact:le_trans hProduct (hPair x).
have hPoint:measure_almost_everywhere mu
    (partial_extended_convergence_locus
      (fun j=>real_total_integrand (F j)) (real_total_integrand (fun x=>chi x*G x))).
  apply:(@measure_almost_everywhere_mono R UT mu hm setT _ _
    (measure_almost_everywhere_true hm))=>x _.
  exists (fun j=>(F j x)%:E),((chi x*G x)%:E);split.
  + move=>j;exact:((real_total_integrand_graph _ _ _).2 erefl).
  + split;first exact:((real_total_integrand_graph _ _ _).2 erefl).
    apply:real_error_extended_order_limit=>e he.
    have hPositive:0<H x+1.
      have:0<=H x:=real_seminorm_nonnegative
        (@current_form_comass_real_norm R h2 n m).1
        (@current_test_value R h2 n U hU m psi (set_val x));lra.
    have [N hN]:=hPointwise x (e/(H x+1)) (divr_gt0 he hPositive).
    exists N=>j hj.
    have hSmall:=hN j hj.
    have hError:=hPair x.
    rewrite /F -mulrBl normrM.
    have hRight:0<=`|G x| :=normr_ge0 _.
    have hScalePositive:0<e/(H x+1):=divr_gt0 he hPositive.
    have hDenNonzero:H x+1!=0:=lt0r_neq0 hPositive.
    have hCancel:e/(H x+1)*(H x+1)=e:=divfK hDenNonzero e.
    have hSmallProduct:=ler_wpM2r hRight (ltW hSmall).
    have hTargetProduct:=ler_wpM2l (ltW hScalePositive) hError.
    have hStrict:e/(H x+1)*H x<e.
      have hStrictDen:e/(H x+1)*H x<e/(H x+1)*(H x+1).
        by rewrite (ltr_pM2l hScalePositive) ltrDl ltr01.
      by rewrite hCancel in hStrictDen.
    exact:le_lt_trans hSmallProduct (le_lt_trans hTargetProduct hStrict).
exact:(measure_bounded_action_integral_limit hm hH hAction hIntegral hDom hPoint).
Qed.

End CurrentSliceRestrictionLimit.

Section CurrentSliceSuperlevelApproximation.
Variable R:realType.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Variable u:X->R.
Hypothesis hu:continuous (u:XT->real_line_metric R).

(** Source for [current_slice_superlevel_approximants_exists]: smooth bounded
    approximants to the characteristic of {u>r}, supported on {u>=r}.
    The construction uses two nested levels for each index and the smooth
    closed-open separator of 4.1.29. *)
Theorem current_slice_superlevel_approximants_exists (r:R):
  exists f:nat->X->R,
    (forall j,norm_class_all_orders hNX (@scalar_absolute_value_norm R) U (f j)) /\
    (forall j x,0<=f j x<=1) /\
    (forall j x,u x<=r->f j x=0) /\
    forall x:current_domain R n U,forall e:R,0<e->exists N:nat,forall j,(N<=j)%N->
      `|f j (set_val x)-@CharacteristicFunction.value R (current_domain R n U)
        (@current_slice_strict_superlevel R n U u r) x|<e.
Proof.
pose g:=@ScalarUnitCutoff.value R.
pose hG:=@ScalarUnitCutoff.laws R.
pose C (j:nat):set XT:=[set x|r+(j.+1%:R:R)^-1<=u x].
pose W:set XT:=[set x|r<u x].
have hC j:closed (C j).
  exact:((@continuous_closedP XT (real_line_metric R) _).1 hu _
    (@closed_ge R (r+(j.+1%:R:R)^-1))).
have hW:open W.
  exact ((@continuousP XT (real_line_metric R) _).1 hu _ (@open_gt R r)).
have hCW j:C j `<=` W.
  move=>x hx.
  have hPositive:0<(j.+1%:R:R)^-1 by rewrite invr_gt0 ltr0n.
  have hGap:r<r+(j.+1%:R:R)^-1 by
    rewrite addrC;exact:ltr_pwDl hPositive (lexx r).
  exact:lt_le_trans hGap hx.
pose raw (j:nat):X->R:=projT1 (cid
  (@finite_norm_smooth_closed_open_separation R X NX hNX n
    (@coordinate_basis R n) (@coordinate_basisP R n) (C j) W (hC j) hW (hCW j))).
have hRaw j:=projT2 (cid
  (@finite_norm_smooth_closed_open_separation R X NX hNX n
    (@coordinate_basis R n) (@coordinate_basisP R n) (C j) W (hC j) hW (hCW j))).
rewrite /raw in hRaw.
pose f (j:nat) (x:X):R:=g (1-raw j x).
have hGClass:norm_class_all_orders (@scalar_absolute_value_norm R)
    (@scalar_absolute_value_norm R) setT g.
  exact:(@scalar_unit_cutoff_class_infinity R
    (fun j=>@ContinuousMultilinear.space R j R^o R^o
      (fun t:R^o=>`|t|) (fun t:R^o=>`|t|)
      (@scalar_absolute_value_norm R) (@scalar_absolute_value_norm R))
    (fun j=>@ContinuousMultilinear.evaluation R j R^o R^o
      (fun t:R^o=>`|t|) (fun t:R^o=>`|t|)
      (@scalar_absolute_value_norm R) (@scalar_absolute_value_norm R))
    (fun j=>@ContinuousMultilinear.norm R j R^o R^o
      (fun t:R^o=>`|t|) (fun t:R^o=>`|t|)
      (@scalar_absolute_value_norm R) (@scalar_absolute_value_norm R))
    (fun j=>@ContinuousMultilinear.laws R j R^o R^o
      (fun t:R^o=>`|t|) (fun t:R^o=>`|t|)
      (@scalar_absolute_value_norm R) (@scalar_absolute_value_norm R))).
have hRawClass j k:norm_class hNX (@scalar_absolute_value_norm R) setT (raw j) k.
  rewrite /raw;exact:(hRaw j).1 k.
have hComposite j k:norm_class hNX (@scalar_absolute_value_norm R) setT (f j) k.
  have hOne:=@norm_class_constant R X R^o NX (fun t:R^o=>`|t|)
    hNX (@scalar_absolute_value_norm R) setT 1 k
    (fun x _=>norm_full_domain_interior NX x).
  have hInput:=@norm_class_subtract R X R^o NX (fun t:R^o=>`|t|)
    hNX (@scalar_absolute_value_norm R) setT (fun _=>1) (raw j) k hOne
    (hRawClass j k).
  exact:(@norm_class_compose_on R X R^o R^o NX (fun t:R^o=>`|t|)
    (fun t:R^o=>`|t|) hNX (@scalar_absolute_value_norm R)
    (@scalar_absolute_value_norm R) setT setT (fun x=>1-raw j x) g k
    (fun _ _=>Logic.I) hInput (hGClass k)).
have hSmooth j:norm_class_all_orders hNX (@scalar_absolute_value_norm R) U (f j).
  move=>k;exact:(@norm_class_open_restriction R X R^o NX (fun t:R^o=>`|t|)
    hNX (@scalar_absolute_value_norm R) setT U (f j) k
    (fun _ _=>Logic.I) hU (hComposite j k)).
have hBounds j x:0<=f j x<=1:=scalar_unit_cutoff_bounds hG (1-raw j x).
have hBelow j x:u x<=r->f j x=0.
  move=>hx.
  have hOff:~W x by move=>hGreater;have:=le_lt_trans hx hGreater;by rewrite ltxx.
  have hRawZero:raw j x=0.
    rewrite /raw;exact:(hRaw j).2.2 x hOff.
  rewrite /f hRawZero subr0.
  exact:(scalar_unit_cutoff_upper hG (lexx 1)).
exists f;split;first exact:hSmooth;split;first exact:hBounds.
split;first exact:hBelow.
pose A:=@current_slice_strict_superlevel R n U u r.
pose chi:=@CharacteristicFunction.value R (current_domain R n U) A.
pose hChi:=@CharacteristicFunction.laws R (current_domain R n U) A.
move=>x e he;case:(pselect (A x))=>hA.
- have hAbove:r<u (set_val x):=hA.
  have hDelta:0<u (set_val x)-r by rewrite subr_gt0;exact:hAbove.
  have [N hN]:=@uniform_mesh_small R 0 1 (u (set_val x)-r) ler01 hDelta.
  exists N=>j hj.
  have hRecip:=hN j hj;rewrite subr0 mul1r in hRecip.
  have hShift:r+(j.+1%:R:R)^-1<r+(u (set_val x)-r).
    by rewrite (ltrD2l r);exact:hRecip.
  have hUsum:r+(u (set_val x)-r)=u (set_val x) by rewrite addrC subrK.
  rewrite hUsum in hShift.
  have hInside:C j (set_val x):=ltW hShift.
  have hRawOne:(raw j (set_val x)=(1:R)).
    rewrite /raw;exact:(hRaw j).2.1 (set_val x) hInside.
  have hInput:@eq R (0:R) ((1:R)-raw j (set_val x)).
    by rewrite hRawOne subrr.
  have hOne:f j (set_val x)=(1:R).
    rewrite /f -hInput.
    exact:(@scalar_unit_cutoff_lower R (@ScalarUnitCutoff.value R) hG 0
      (lexx 0)).
  by rewrite hOne (characteristic_on_set hChi hA) subrr normr0.
- exists 0%N=>j _.
  have hBelowLevel:u (set_val x)<=r.
    rewrite /current_slice_strict_superlevel in hA.
    by rewrite leNgt;apply/negP.
  rewrite (hBelow j _ hBelowLevel) (characteristic_off_set hChi hA) subrr normr0.
  exact:he.
Qed.

End CurrentSliceSuperlevelApproximation.

Section CurrentSliceCutoffChoice.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation E0:=(@current_smooth_space R h2 n U hU 0%N).
Local Notation ev0:=(@current_smooth_value R h2 n U hU 0%N).
Local Notation d0:=(@smooth_current_exterior_derivative R h2 n 0%N U hU).
Variable u:X->R.
Hypothesis hu:continuous (u:XT->real_line_metric R).

(** Source for [current_slice_test_value_outside_support]: original compact
    tests vanish outside their topological support.  This elementary adapter
    is used to annihilate products below the cutoff transition. *)
Theorem current_slice_test_value_outside_support k
    (psi:@current_test_space R h2 n U hU k) x:
  ~@current_test_support R h2 n k U hU psi x->
    @current_test_value R h2 n U hU k psi x=0.
Proof.
move=>hOutside;case:(pselect (U x))=>hx.
- apply:contrapT=>hNonzero;apply:hOutside;split=>//.
  exact:(@subset_closure XT _ x hNonzero).
- exact:(@smooth_test_value_outside R X (A_m X R^o k) NX
    (@current_form_comass R h2 n k) hNX (@current_form_comass_real_norm R h2 n k)
    U (@current_smooth_space R h2 n U hU k) (@current_smooth_value R h2 n U hU k)
    (@current_smooth_space_laws R h2 n U hU k) psi x hx).
Qed.

(** Source for [current_slice_cutoff_alpha_exists]: the choice of alpha on
    printed p. 396.  Two intermediate levels are inserted between the
    boundary bound and a.  The closed set {u>=d} is separated from the
    complement of {u>c} by the smooth separator of 4.1.29.  Its support is
    not assumed compact; the final current has compact support separately. *)
Theorem current_slice_cutoff_alpha_exists (B:set X) (p a:R):
  p<a->(forall x,B x->u x<p)->
  exists alpha:E0,exists c d:R,
    p<c/\c<d/\d<a/\
    smooth_function_support hNX U ev0 alpha `<=` [set x|c<=u x]/\
    (forall x,U x->a<=u x->ev0 alpha x=@zero_form R X R^o 1)/\
    forall x,U x->d<u x->@current_smooth_value R h2 n U hU 1%N (d0 alpha) x=0.
Proof.
move=>hpa hBound.
pose c:R:=(p+a)/2.
pose d:R:=(p+3*a)/4.
pose C:set XT:=[set x|d<=u x].
pose W:set XT:=[set x|c<u x].
have hpcd:p<c/\c<d/\d<a by rewrite /c/d;lra.
have hC:closed C.
  exact:((@continuous_closedP XT (real_line_metric R) _).1 hu _ (@closed_ge R d)).
have hW:open W.
  exact ((@continuousP XT (real_line_metric R) _).1 hu _ (@open_gt R c)).
have hCW:C `<=` W by move=>x hx;exact:lt_le_trans hpcd.2.1 hx.
have [f [hf [hOne hZero]]]:=@finite_norm_smooth_closed_open_separation
  R X NX hNX n (@coordinate_basis R n) (@coordinate_basisP R n) C W hC hW hCW.
have hfU:norm_class_all_orders hNX (@scalar_absolute_value_norm R) U f.
  move=>k;exact:(@norm_class_open_restriction R X R^o NX (fun t:R^o=>`|t|)
    hNX (@scalar_absolute_value_norm R) (fun _=>True) U f k
    (fun _ _=>Logic.I) hU (hf k)).
have [alpha hAlpha]:=current_slice_smooth_scalar_realisation h2 hU hfU.
exists alpha,c,d;split;first exact:hpcd.1.
split;first exact:hpcd.2.1;split;first exact:hpcd.2.2.
split.
- apply:current_slice_smooth_scalar_support_below=>// x hx hxc.
  rewrite hAlpha //.
  have hOff:~W x.
    rewrite /W=>hcu.
    by have:=lt_trans hxc hcu;rewrite ltxx.
  by rewrite (hZero x hOff) linear0.
split.
- move=>x hx hax;rewrite hAlpha // hOne //;exact:ltW (lt_le_trans hpcd.2.2 hax).
- pose V:set X:=U `&` [set x|d<u x].
  have hOpenU:@open XT U.
    rewrite openE=>x hx.
    exact:((@norm_domain_interior_neighbourhood R X NX hNX U x).1 (hU x hx)).
  have hV:@open XT V.
    apply:openI=>//.
    exact ((@continuousP XT (real_line_metric R) _).1 hu _ (@open_gt R d)).
  have hVU:V `<=` U by move=>x hx;exact:hx.1.
  have hOneV x:V x->ev0 alpha x=@zero_form R X R^o 1.
    move=>hx;have hxU:U x:=hx.1.
    rewrite hAlpha // hOne //;exact:ltW hx.2.
  have hLocal:=@current_slice_smooth_scalar_local_constant R h2 n U hU alpha V
    (@zero_form R X R^o 1) hV hVU hOneV.
  move=>x hxU hxd;apply:hLocal;split=>//.
Qed.

(** Source for [current_slice_contraction_disjoint_coefficient_support]:
    a smooth contraction is zero when the support of its coefficient is
    disjoint from the support of the current.  This is the annihilation
    used for (boundary X) contracted alpha on p. 396. *)
Theorem current_slice_contraction_disjoint_coefficient_support k p
    (alpha:@current_smooth_space R h2 n U hU k)
    (T:@current_space R h2 n U hU (k+p)):
  (forall x,@current_support R h2 n U hU (k+p) T x->
    ~smooth_function_support hNX U (@current_smooth_value R h2 n U hU k) alpha x)->
  @current_contraction R h2 n k p U hU alpha T=0.
Proof.
move=>hDisjoint;apply:(@current_values_extensional R h2 n p U hU)=>psi.
rewrite current_contraction_evaluation linear0.
change (current_value h2 hU (k+p) T (current_test_form_product p alpha psi)=0).
have hLeft:=@current_test_form_product_left_support R h2 n k p U hU alpha psi.
apply:(@current_test_disjoint_support_zero R h2 n (k+p) U hU T
  (@current_test_form_product R h2 n k p U hU alpha psi))=>x hT hProduct.
exact:(hDisjoint x hT) (hLeft x hProduct).
Qed.

End CurrentSliceCutoffChoice.

Section CurrentSliceCutoffCurrent.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation C:=(fun k=>@current_space R h2 n U hU k).
Local Notation E0:=(@current_smooth_space R h2 n U hU 0%N).
Local Notation ev0:=(@current_smooth_value R h2 n U hU 0%N).
Local Notation d0:=(@smooth_current_exterior_derivative R h2 n 0%N U hU).
Local Notation bd:=(@current_boundary R h2 n m U hU).
Local Notation P k p:=(@current_contraction R h2 n k p U hU).
Variable X0:C m.+1.
Hypothesis hNormal:@is_normal_current R h2 n U hU m.+1 X0.
Variable alpha:E0.
Local Notation T:=(P 0%N m.+1 alpha X0).

(** Source for [current_slice_cutoff_normal]: the smooth scalar contraction
    T=X contracted alpha is normal, as asserted on p. 396.  No extra mass,
    support-measurability or coefficient-support hypothesis is required. *)
Theorem current_slice_cutoff_normal:@is_normal_current R h2 n U hU m.+1 T.
Proof.
have hNormalT:=@normal_current_smooth_contraction R h2 n U hU 0%N m.+1 alpha X0 hNormal.
exact hNormalT.
Qed.

(** Source for [current_slice_cutoff_support]: support T is contained in
    support X, by the general locality of original contraction. *)
Theorem current_slice_cutoff_support:
  @current_support R h2 n U hU m.+1 T `<=`
    @current_support R h2 n U hU m.+1 X0.
Proof.
exact:(@current_contraction_support_subset R h2 n 0%N m.+1 U hU alpha X0).
Qed.

(** Source for [current_slice_cutoff_boundary]: when alpha is supported away
    from spt(boundary X), its boundary contraction vanishes and
    boundary T=-X contracted d alpha, the signed formula on p. 396. *)
Theorem current_slice_cutoff_boundary:
  (forall x,@current_support R h2 n U hU m (bd X0) x->
    ~smooth_function_support hNX U ev0 alpha x)->
  bd T=-P 1%N m (d0 alpha)
    (@current_degree_transport R h2 n U hU (0+m).+1 (1+m) (esym (addSn 0 m)) X0).
Proof.
move=>hAway.
have hVertex:=@current_scalar_boundary_contraction R h2 n m U hU X0 alpha.
rewrite (@current_slice_contraction_disjoint_coefficient_support
  R h2 n U hU 0%N m alpha (bd X0) hAway) in hVertex.
by rewrite sub0r in hVertex.
Qed.

End CurrentSliceCutoffCurrent.

Section CurrentSliceCutoffHighLevels.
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
Local Notation E0:=(@current_smooth_space R h2 n U hU 0%N).
Local Notation ev0:=(@current_smooth_value R h2 n U hU 0%N).
Local Notation d0:=(@smooth_current_exterior_derivative R h2 n 0%N U hU).
Local Notation C k:=(@current_space R h2 n U hU k).
Local Notation DT k:=(@current_test_space R h2 n U hU k).
Local Notation bd k:=(@current_boundary R h2 n k U hU).
Local Notation P k p:=(@current_contraction R h2 n k p U hU).
Variable u:X->R.
Hypothesis hu:continuous (u:XT->real_line_metric R).
Variable X0:C m.+1.
Hypothesis hNormal:@is_normal_current R h2 n U hU m.+1 X0.
Variable alpha:E0.
Local Notation T:=(P 0%N m.+1 alpha X0).
Local Notation hT:=(@current_slice_cutoff_normal R h2 n m U hU X0 hNormal alpha).
Local Notation hBT:=(hT.1.2).
Variables a r:R.
Hypothesis har:a<=r.
Variables c d:R.
Hypothesis hda:d<a.
Hypothesis hAway:forall x,@current_support R h2 n U hU m (bd m X0) x->u x<c.
Hypothesis hAlphaSupport:
  smooth_function_support hNX U ev0 alpha `<=` [set x|c<=u x].
Hypothesis hAlphaOne:forall x,U x->a<=u x->ev0 alpha x=@zero_form R X R^o 1.
Hypothesis hAlphaDerivative:forall x,U x->d<u x->
  @current_smooth_value R h2 n U hU 1%N (d0 alpha) x=0.

(** Source for [current_slice_cutoff_alpha_boundary_disjoint]: the level gap
    makes the cutoff support disjoint from the boundary support. *)
Lemma current_slice_cutoff_alpha_boundary_disjoint x:
  @current_support R h2 n U hU m (bd m X0) x->
    ~smooth_function_support hNX U ev0 alpha x.
Proof.
move=>hx hSupport.
have hLevel:c<=u x by apply:hAlphaSupport;exact:hSupport.
have hBelow:u x<c by apply:hAway;exact:hx.
have hNo:=lt_le_trans hBelow hLevel.
by rewrite ltxx in hNo.
Qed.

(** Source for [current_slice_cutoff_boundary_formula]: the signed boundary
    formula of p. 396, now specialised to the chosen level gap. *)
Lemma current_slice_cutoff_boundary_formula:
  bd m T=-P 1%N m (d0 alpha)
    (@current_degree_transport R h2 n U hU (0+m).+1 (1+m) (esym (addSn 0 m)) X0).
Proof.
apply:(@current_slice_cutoff_boundary R h2 n m U hU X0 alpha).
exact:current_slice_cutoff_alpha_boundary_disjoint.
Qed.

End CurrentSliceCutoffHighLevels.

Section CurrentSliceCutoffRepresentedNormal.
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
Local Notation E0:=(@current_smooth_space R h2 n U hU 0%N).
Local Notation ev0:=(@current_smooth_value R h2 n U hU 0%N).
Local Notation d0:=(@smooth_current_exterior_derivative R h2 n 0%N U hU).
Local Notation bd:=(@current_boundary R h2 n m U hU).
Local Notation P k p:=(@current_contraction R h2 n k p U hU).
Variable X0:C m.+1.
Hypothesis hX:@is_integration_representable_current R h2 n m.+1 U hU X0.
Variable alpha:E0.
Local Notation T:=(P 0%N m.+1 alpha X0).

(** Source for [current_slice_cutoff_normal_from_boundary_support]: if the
    scalar coefficient is supported away from the spatial boundary, the
    contracted current is normal.  The input current need not be normal: its
    boundary representation is replaced by the derivative contraction using
    the proved boundary identity. *)
Theorem current_slice_cutoff_normal_from_boundary_support
    (K:smooth_compact_set hNX U):
  @current_support R h2 n U hU m.+1 X0 `<=` smooth_compact_carrier K->
  (forall x,@current_support R h2 n U hU m (bd X0) x->
    ~smooth_function_support hNX U ev0 alpha x)->
  @is_normal_current R h2 n U hU m.+1 T.
Proof.
move=>hKX hAway.
have hT:=@current_contraction_represented R h2 n 0%N m.+1 U hU alpha X0 hX.
have hDerivative:=@current_contraction_represented R h2 n 1%N m U hU
  (d0 alpha)
  (@current_degree_transport R h2 n U hU (0+m).+1 (1+m) (esym (addSn 0 m))
    X0)
  (@represented_current_degree_transport R h2 n U hU (0+m).+1 (1+m)
    (esym (addSn 0 m)) X0 hX).
have hNegative:=@represented_current_difference R h2 n m U hU 0
  (P 1%N m (d0 alpha)
    (@current_degree_transport R h2 n U hU (0+m).+1 (1+m)
      (esym (addSn 0 m)) X0))
  (@represented_current_zero R h2 n m U hU) hDerivative.
rewrite sub0r in hNegative.
split.
- split.
  + exact:hT.
  + have hFormula:=@current_slice_cutoff_boundary R h2 n m U hU X0 alpha hAway.
    change (@is_integration_representable_current R h2 n m U hU (bd T)).
    by rewrite hFormula.
- apply:(@current_support_compact_bound R h2 n m.+1 U hU K T).
  exact:(subset_trans
    (@current_contraction_support_subset R h2 n 0%N m.+1 U hU alpha X0) hKX).
Qed.

End CurrentSliceCutoffRepresentedNormal.

Section CurrentSliceCutoffMassNegation.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation C:=(@current_space R h2 n U hU m).
Local Notation M:=(@CurrentMass.value R h2 n m U hU).

(** Source for [current_slice_cutoff_mass_negate]: the original mass is
    invariant under negation, including the infinite endpoint. *)
Lemma current_slice_cutoff_mass_negate (T:C):M (-T)=M T.
Proof.
case:(ltP (M T) (+oo)%E)=>hFinite;first exact:current_finite_mass_negation.
case:(ltP (M (-T)) (+oo)%E)=>hNegFinite.
- have hNegNeg:M (- -T)=M (-T):=current_finite_mass_negation hNegFinite.
  have hBack:(M T< +oo)%E by rewrite -[T]opprK hNegNeg.
  by have:=lt_le_trans hBack hFinite;rewrite ltxx.
- have hInf:M T=+oo%E by apply/eqP;rewrite eq_le hFinite leey.
  have hNegInf:M (-T)=+oo%E by apply/eqP;rewrite eq_le hNegFinite leey.
  by rewrite hInf hNegInf.
Qed.

End CurrentSliceCutoffMassNegation.
