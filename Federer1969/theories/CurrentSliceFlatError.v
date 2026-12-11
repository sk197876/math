(** Federer (1969), 4.2.1, printed p. 395: the exact flat error for a
    measurable scalar coefficient close to the strict-superlevel
    characteristic coefficient.  All contractions are the original
    measurable current contractions, with explicit local-summability
    witnesses for the two original variation measures. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import ScalarCoefficients Hom TensorUP Bilinear
  RealNormUP RealFunctionalNormUP RealMetricBackground NormBoundedLinearTopology
  ScalarApproximateTargetTopology
  NormMetric NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading AlternatingForms
  AlternatingZero AlternatingProduct AlternatingPairing PairingLinear
  ZeroFormScalarProduct CurrentDomain CurrentSpaces CurrentEvaluation
  CurrentPointEvaluation CurrentCoefficientNorms CurrentCoefficientCompleteness
  CurrentDualNorm CurrentZeroCovectorMaps
  CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMeasurableMultiplierUP CurrentMeasurableProductCoefficients
  CurrentMeasurableProducts CurrentMeasurableMultiplierSupport CurrentMeasurableRestriction
  CurrentCharacteristicContraction CurrentMeasurableRestrictionVariation
  CurrentMassUP CurrentMassSealed CurrentMassRepresentation CurrentMassBasic
  CurrentFiniteMassHomogeneity
  CurrentGlobalComassBound ExtendedSupremumUP
  CurrentBoundary CurrentBoundarySupport CurrentSupportGeometry
  CurrentSupportLinearUnion CurrentSupportNegate SmoothCompactSet
  CurrentFlatNorm CurrentFlatDualSeminormBasic CurrentFlatMassComparison
  CurrentFlatSequenceLimitUP CurrentFlatSequenceLimits CurrentFlatFiniteArithmetic
  CurrentWeakSequenceLimit
  CurrentSlicesUP NormalCurrentsUP NormalCurrentFiniteMass
  PartialFunctionUP PartialFunctionBasic
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic RadonMeasureUP
  RadonBorelRegularity TopologicalBorel BorelFunctionBasic PartialExtendedOrderLoci
  MeasureIntegralUP MeasureIntegralComparison MeasureIntegralUniqueness
  MeasureSubsetIntegral SummableRealFunctionUP SummableRealArithmetic
  CharacteristicFunctionUP CharacteristicFunctionSealed
  CharacteristicRadonLocalIntegral MeasureExtendedCharacteristicIntegral
  MeasurableTotalBasic MeasurableNormedFunctionUP MeasurableTotalNormedArithmetic
  MeasurableCompactNormIntegral
  ContinuousRadonFieldLocalIntegral CurrentScalarProductNorm
  SeparableVectorLone VectorDaniellRationalSpan
  ExtendedRealOrderLimit ExtendedOrderLimitTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ZeroFormSummability.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n:nat.
Local Notation X:=(R_n R n).
Local Notation UT:=(current_domain R n).
Local Notation Y:=(A_m X R^o 0%N).
Local Notation NY:=(@current_form_comass R h2 n 0%N).
Local Notation hNY:=(@current_form_comass_real_norm R h2 n 0%N).

(** Source for [current_slice_zero_form_continuous]: the existing linear
    conversion from scalars to zero-forms is continuous with its exact
    absolute-value norm. *)
Lemma current_slice_zero_form_continuous (U:set X) (f:UT U->R):
  continuous (f:UT U->real_line_metric R)->
  continuous (fun x:UT U=>(@zero_form R X R^o (f x):real_norm_metric_space hNY)).
Proof.
move=>hf.
have hMap:=@norm_bounded_linear_continuous R R^o Y
  (fun c:R^o=>`|c|) NY (@scalar_absolute_value_norm R) hNY
  (@current_scalar_zero_form R n) (@current_scalar_zero_form_bounded R h2 n).
have hZero:continuous (fun c:real_line_metric R=>
    (@zero_form R X R^o c:real_norm_metric_space hNY)).
  move=>c;exact:(continuous_comp (@real_scalar_norm_identity_continuous R c) (hMap c)).
move=>x;exact:(continuous_comp (hf x) (hZero (f x))).
Qed.

(** Source for [current_slice_continuous_zero_form_locally_summable]:
    continuous scalar coefficients have the actual local-summability
    evidence required by the measurable zero-form contraction. *)
Theorem current_slice_continuous_zero_form_locally_summable
    (U:set X) (mu:set (UT U)->\bar R) (hm:is_measure mu)
    (hr:is_radon_measure mu) (f:UT U->R):
  continuous (f:UT U->real_line_metric R)->
  is_locally_summable_current_field hNY mu (fun x=>@zero_form R X R^o (f x)).
Proof.
move=>hf;apply:(@continuous_radon_field_locally_summable R (UT U) Y NY hNY mu hm hr).
exact:current_slice_zero_form_continuous hf.
Qed.

(** Source for [current_slice_zero_form_locally_summable_of_scalar]:
    linear postcomposition by [zero_form] transports scalar local
    summability without changing the compact norm integrals. *)
Theorem current_slice_zero_form_locally_summable_of_scalar
    (U:set X) (mu:set (UT U)->\bar R) (hm:is_measure mu) (f:UT U->R):
  is_locally_summable_current_field (@scalar_absolute_value_norm R) mu f->
  is_locally_summable_current_field hNY mu (fun x=>@zero_form R X R^o (f x)).
Proof.
move=>[hMeas hIntegral].
have hMap:=@norm_bounded_linear_continuous R R^o Y
  (fun c:R^o=>`|c|) NY (@scalar_absolute_value_norm R) hNY
  (@current_scalar_zero_form R n) (@current_scalar_zero_form_bounded R h2 n).
have hZero:continuous (fun c:real_norm_metric_space (@scalar_absolute_value_norm R)=>
    (@zero_form R X R^o c:real_norm_metric_space hNY)).
  exact:hMap.
split.
- exact:(@measurable_total_borel_postcomposition R (UT U)
    (real_norm_metric_space (@scalar_absolute_value_norm R))
    (real_norm_metric_space hNY) mu hm f _ hMeas (continuous_borel_function hZero)).
- move=>K hK;have [c hc]:=hIntegral K hK;exists c.
  have hNorm:(fun x:UT U=>NY (@zero_form R X R^o (f x)))=(fun x=>`|f x|).
    apply:funext=>x.
    change (@current_form_comass R h2 n 0%N
      (@current_scalar_zero_form R n (f x))=`|f x|).
    by rewrite current_zero_form_coefficient_norm current_scalar_zero_form_inverse.
  by rewrite hNorm.
Qed.

(** Source for [current_slice_zero_form_characteristic_locally_summable]:
    a variation-measurable set has the actual characteristic zero-form
    summability evidence on every Radon variation measure. *)
Theorem current_slice_zero_form_characteristic_locally_summable
    (U:set X) (mu:set (UT U)->\bar R) (hm:is_measure mu)
    (hr:is_radon_measure mu) (A:set (UT U))
    (hA:measure_measurable mu A):
  is_locally_summable_current_field hNY mu
    (fun x=>@zero_form R X R^o (@CharacteristicFunction.value R (UT U) A x)).
Proof.
exact:(@current_slice_zero_form_locally_summable_of_scalar U mu hm
  (@CharacteristicFunction.value R (UT U) A)
  (@characteristic_radon_locally_summable R (UT U) mu hm hr A
    (@CharacteristicFunction.value R (UT U) A)
    (@CharacteristicFunction.laws R (UT U) A) hA)).
Qed.
End ZeroFormSummability.

Section ZeroFormSharpMass.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation UT:=(current_domain R n).
Local Notation Y:=(A_m X R^o 0%N).
Local Notation NY:=(fun d=>@current_form_comass R h2 n d).
Local Notation hNY:=(fun d=>@current_form_comass_real_norm R h2 n d).
Local Notation NZ:=(@current_vector_mass R h2 n m).
Local Notation M:=(@CurrentMass.value R h2 n m).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Arguments hU:clear implicits.
Variable T:@current_space R h2 n U hU m.
Hypothesis hT:@is_integration_representable_current R h2 n m U hU T.
Local Notation mu:=(@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation eta:=(@NormalisedCurrent.auxiliary_density R h2 n m U hU T hT).
Local Notation hNormal:=(@NormalisedCurrent.laws R h2 n m U hU T hT).
Local Notation hm:=(distribution_representation_measure
  (normalised_distribution_representation_laws hNormal)).

(** Source for [current_zero_form_measurable_contraction_mass_bound]:
    sharp coefficient-one mass comparison on a measurable support B.  The
    coefficient L is explicit; no generic bilinear estimate replaces it. *)
Theorem current_zero_form_measurable_contraction_mass_bound
    (f:UT U->Y) (hf:is_locally_summable_current_field (hNY 0%N) mu f)
    (B:set (UT U)) (hB:measure_measurable mu B) (L:R):
  (forall x,B x->NY 0%N (f x)<=L)->
  (forall x,~B x->f x=0)->
  (M (@current_measurable_contraction R h2 n 0%N m U hU T hT f hf)
    <=L%:E*mu B)%E.
Proof.
move=>hBound hOff.
pose S:=@current_measurable_contraction R h2 n 0%N m U hU T hT f hf.
apply:(extended_supremum_least (@CurrentMass.laws R h2 n m U hU S))
  =>a[psi[hPsi <-]].
pose u:=fun x:UT U=>pairing (eta x)
  (form_wedge h2 (scalar_bilinear R) (f x)
    (@current_test_value R h2 n U hU m psi (set_val x))).
pose chi:=@CharacteristicFunction.value R (UT U) B.
pose c : \bar R:=if pselect (exists x,B x) then L%:E else 0.
have hChi:=@CharacteristicFunction.laws R (UT U) B.
have hAction:=@current_measurable_contraction_action
  R h2 n 0%N m U hU T hT f hf psi.
change (is_measure_integral mu (real_total_integrand u)
  (@current_value R h2 n U hU m S psi)%:E) in hAction.
have hC:(0<=c)%E.
  rewrite /c;case:(pselect (exists x,B x))=>[[x hx]|hNone];last exact:lexx.
  rewrite lee_fin;exact:(le_trans (real_seminorm_nonnegative (hNY 0%N).1 (f x))
    (hBound x hx)).
have hCValue:(c*mu B)%E=(L%:E*mu B)%E.
  rewrite /c;case:(pselect (exists x,B x))=>hSome;first by [].
  have hB0:B=set0.
    apply/seteqP;split=>x hx;last by [].
    exfalso;apply:hSome;by exists x.
  have hMuB:mu B=0 by rewrite hB0 (measure_empty hm).
  by rewrite hMuB !mule0.
have hUpper:is_measure_integral mu
    (partial_function_total (fun x=>(c*(chi x)%:E)%E)) (c*mu B)%E.
  exact:(@measure_nonnegative_extended_characteristic_integral
    R (UT U) mu hm B chi c hChi hB hC).
have hPoint x:((u x)%:E<=c*(chi x)%:E)%E.
  case:(pselect (B x))=>hx.
  - have hCval:c=L%:E.
      rewrite /c;case:(pselect (exists y,B y))=>hSome//.
      exfalso;apply:hSome;by exists x.
    have hTest:NY m (@current_test_value R h2 n U hU m psi (set_val x))<=1.
      exact:((@current_global_comass_bound R h2 n m U
        (@current_test_value R h2 n U hU m psi) 1).1 hPsi
        (set_val x) (set_valP x)).
    have hProduct:NY 0%N (f x)*NY m
        (@current_test_value R h2 n U hU m psi (set_val x))<=L.
      have h:=ler_wpM2l (real_seminorm_nonnegative (hNY 0%N).1 (f x)) hTest.
      rewrite mulr1 in h;exact:(le_trans h (hBound x hx)).
    have hWedge:=@current_zero_form_comass_wedge_bound R h2 n m (f x)
      (@current_test_value R h2 n U hU m psi (set_val x)).
    have hPairing:=real_functional_norm_bound
      (@current_mass_pairing_norm R h2 n m (eta x))
      (form_wedge h2 (scalar_bilinear R) (f x)
        (@current_test_value R h2 n U hU m psi (set_val x))).
    have hDensity:NZ (eta x)*NY m
        (form_wedge h2 (scalar_bilinear R) (f x)
          (@current_test_value R h2 n U hU m psi (set_val x)))<=
        NY m (form_wedge h2 (scalar_bilinear R) (f x)
          (@current_test_value R h2 n U hU m psi (set_val x))).
      have h:=ler_wpM2r (real_seminorm_nonnegative (hNY m).1
        (form_wedge h2 (scalar_bilinear R) (f x)
          (@current_test_value R h2 n U hU m psi (set_val x))))
        (normalised_distribution_density_unit_bound hNormal x).
      by rewrite mul1r in h.
    rewrite hCval /chi (characteristic_on_set hChi hx) mule1 lee_fin /u.
    apply:(le_trans (ler_norm _));apply:(le_trans hPairing).
    apply:(le_trans hDensity);exact:(le_trans hWedge hProduct).
  - have hZero:u x=0.
      rewrite /u (hOff x hx)
        (bil0l (@form_wedge_bilinear R h2 X R^o _ (scalar_bilinear R) 0 m) _).
      by rewrite (bil0r (@pairing_bilinear R X R^o m)).
    by rewrite hZero /chi (characteristic_off_set hChi hx) mule0.
have hOrder:measure_almost_everywhere mu
    (partial_extended_le_locus (real_total_integrand u)
      (partial_function_total (fun x=>(c*(chi x)%:E)%E))).
  apply:(@measure_almost_everywhere_mono R (UT U) mu hm setT _ _
    (measure_almost_everywhere_true hm))=>x _.
  exists (u x)%:E,(c*(chi x)%:E)%E;split.
  - by apply/real_total_integrand_graph.
  split;first by [];exact:hPoint.
have hCompare:=measure_integral_monotone hm hAction hUpper hOrder.
by rewrite hCValue in hCompare.
Qed.
End ZeroFormSharpMass.

Section CharacteristicContractionExactMass.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation UT:=(current_domain R n).
Local Notation hNY:=(@current_form_comass_real_norm R h2 n 0%N).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Arguments hU:clear implicits.
Variable T:@current_space R h2 n U hU m.
Hypothesis hT:@is_integration_representable_current R h2 n m U hU T.
Local Notation mu:=(@NormalisedCurrent.measure R h2 n m U hU T hT).
Variable A:set (UT U).
Hypothesis hA:measure_measurable mu A.
Local Notation chi:=(@CharacteristicFunction.value R (UT U) A).

(** Source for [current_slice_characteristic_contraction_mass]: the exact
    original restriction mass formula transported through the characteristic
    contraction identity. *)
Theorem current_slice_characteristic_contraction_mass
    (hPhi:is_locally_summable_current_field hNY mu
      (fun x=>@zero_form R X R^o (chi x))):
  @CurrentMass.value R h2 n m U hU
    (@current_measurable_contraction R h2 n 0%N m U hU T hT
      (fun x=>@zero_form R X R^o (chi x)) hPhi)=mu A.
Proof.
rewrite (@current_characteristic_contraction_restriction R h2 n m U hU T hT A hA
  (fun x=>@zero_form R X R^o (chi x)) hPhi (fun x=>refl_equal _)).
exact:current_measurable_restriction_mass.
Qed.
End CharacteristicContractionExactMass.

Section ZeroFormContractionDifference.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation UT:=(current_domain R n).
Local Notation Y:=(A_m X R^o 0%N).
Local Notation hNY:=(@current_form_comass_real_norm R h2 n 0%N).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Arguments hU:clear implicits.
Variable T:@current_space R h2 n U hU m.
Hypothesis hT:@is_integration_representable_current R h2 n m U hU T.
Local Notation mu:=(@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation eta:=(@NormalisedCurrent.auxiliary_density R h2 n m U hU T hT).
Local Notation hm:=(distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU T hT))).

(** Source for [current_zero_form_measurable_contraction_subtract]:
    subtraction of zero-form coefficients is subtraction of the actual
    contractions.  The third summability witness is retained explicitly. *)
Theorem current_zero_form_measurable_contraction_subtract
    (f g:UT U->Y) (hf:is_locally_summable_current_field hNY mu f)
    (hg:is_locally_summable_current_field hNY mu g)
    (hfg:is_locally_summable_current_field hNY mu (fun x=>f x-g x)):
  @current_measurable_contraction R h2 n 0%N m U hU T hT (fun x=>f x-g x) hfg=
  @current_measurable_contraction R h2 n 0%N m U hU T hT f hf-
  @current_measurable_contraction R h2 n 0%N m U hU T hT g hg.
Proof.
apply:(@current_values_extensional R h2 n m U hU)=>psi.
pose ev:=@current_test_value R h2 n U hU m psi.
pose u x:=pairing (eta x) (form_wedge h2 (scalar_bilinear R) (f x) (ev (set_val x))).
pose v x:=pairing (eta x) (form_wedge h2 (scalar_bilinear R) (g x) (ev (set_val x))).
pose w x:=pairing (eta x) (form_wedge h2 (scalar_bilinear R) (f x-g x) (ev (set_val x))).
have hW:=@current_measurable_contraction_action
  R h2 n 0%N m U hU T hT (fun x=>f x-g x) hfg psi.
have hU0:=@current_measurable_contraction_action R h2 n 0%N m U hU T hT f hf psi.
have hV0:=@current_measurable_contraction_action R h2 n 0%N m U hU T hT g hg psi.
change (is_measure_integral mu (real_total_integrand w)
  (@current_value R h2 n U hU m
    (@current_measurable_contraction R h2 n 0%N m U hU T hT
      (fun x=>f x-g x) hfg) psi)%:E) in hW.
change (is_measure_integral mu (real_total_integrand u)
  (@current_value R h2 n U hU m
    (@current_measurable_contraction R h2 n 0%N m U hU T hT f hf) psi)%:E) in hU0.
change (is_measure_integral mu (real_total_integrand v)
  (@current_value R h2 n U hU m
    (@current_measurable_contraction R h2 n 0%N m U hU T hT g hg) psi)%:E) in hV0.
have hPoint:w= (fun x=>u x-v x).
  apply:funext=>x;rewrite /w /u /v.
  by rewrite (bilBl (@form_wedge_bilinear R h2 X R^o _ (scalar_bilinear R) 0 m))
    (bilBr (@pairing_bilinear R X R^o m)).
rewrite hPoint in hW.
have hSubtract:=@real_total_integral_subtract R (UT U) mu hm u v _ _ hU0 hV0.
rewrite -!current_point_evaluation_values !linearB.
exact:(EFin_inj (measure_integral_unique hW hSubtract)).
Qed.
End ZeroFormContractionDifference.

Section UnitZeroFormDifference.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n:nat.
Local Notation X:=(R_n R n).
Local Notation UT:=(current_domain R n).
Local Notation Y:=(A_m X R^o 0%N).
Local Notation NY:=(@current_form_comass R h2 n 0%N).
Local Notation hNY:=(@current_form_comass_real_norm R h2 n 0%N).
Variable U:set X.
Variable B:set (UT U).
Variable f f0:UT U->R.
Local Notation g:=(fun x=>@zero_form R X R^o (f x)-@zero_form R X R^o (f0 x)).
Hypothesis hBound:forall x,B x->`|f x-f0 x|<=1.
Hypothesis hOff:forall x,~B x->f x-f0 x=0.

(** Source for [current_slice_unit_zero_form_difference_locally_summable]:
    a measurable unit-bounded coefficient difference supported in B is
    locally summable for every Radon variation measure. *)
Theorem current_slice_unit_zero_form_difference_locally_summable
    (mu:set (UT U)->\bar R) (hm:is_measure mu) (hr:is_radon_measure mu)
    (hf:is_locally_summable_current_field hNY mu (fun x=>@zero_form R X R^o (f x)))
    (hf0:is_locally_summable_current_field hNY mu (fun x=>@zero_form R X R^o (f0 x))):
  is_locally_summable_current_field hNY mu g.
Proof.
have [D hD]:=rational_dense_subspace_exists (@current_form_separable R h2 n 0%N).
have hF:is_measurable_normed_function mu
    (partial_function_total (fun x:UT U=>(@zero_form R X R^o (f x):real_norm_metric_space hNY))).
  exact:(@measurable_separable_vector_total R (UT U) Y NY hNY D hD mu hm _ hf.1).
have hF0:is_measurable_normed_function mu
    (partial_function_total (fun x:UT U=>(@zero_form R X R^o (f0 x):real_norm_metric_space hNY))).
  exact:(@measurable_separable_vector_total R (UT U) Y NY hNY D hD mu hm _ hf0.1).
have hNeg:=@measurable_normed_total_scale R (UT U) Y NY hNY mu hm (-1) _ hF0.
have hAdd0:=@measurable_normed_total_add R (UT U) Y NY hNY mu hm _ _ hF hNeg.
have hValues:(fun x:UT U=>@zero_form R X R^o (f x)+
    (-1)*:(@zero_form R X R^o (f0 x):Y))=g.
  apply:funext=>x;by rewrite scaleN1r.
have hAdd:is_measurable_normed_function mu
    (partial_function_total (fun x:UT U=>(g x:real_norm_metric_space hNY))).
  by rewrite -hValues.
split;first exact:hAdd.1.
move=>K hK;apply:(@measurable_compact_norm_integral R (UT U) Y NY hNY mu hm hr
  (fun x=>g x) K 1 hAdd.1 hK ler01)=>x _.
have hValue:g x=@zero_form R X R^o (f x-f0 x) by rewrite /g -linearB.
rewrite hValue.
case:(pselect (B x))=>hx;last first.
- rewrite (hOff hx).
  change (@current_form_comass R h2 n 0%N
    (@current_scalar_zero_form R n 0)<=1).
  rewrite current_zero_form_coefficient_norm current_scalar_zero_form_inverse normr0.
  exact:ler01.
- change (@current_form_comass R h2 n 0%N
    (@current_scalar_zero_form R n (f x-f0 x))<=1).
  rewrite current_zero_form_coefficient_norm current_scalar_zero_form_inverse.
  exact:hBound hx.
Qed.
End UnitZeroFormDifference.

Section CurrentSliceRadialQ.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation UT:=(current_domain R n).
Local Notation Y:=(A_m X R^o 0%N).
Local Notation NY:=(@current_form_comass R h2 n 0%N).
Local Notation hNY:=(@current_form_comass_real_norm R h2 n 0%N).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation C:=(fun d=>@current_space R h2 n U hU d).
Local Notation bd:=(@current_boundary R h2 n m U hU).
Variable T:C m.+1.
Variable hT:@is_integration_representable_current R h2 n m.+1 U hU T.
Variable hBT:@is_integration_representable_current R h2 n m U hU (bd T).
Local Notation muT:=(@NormalisedCurrent.measure R h2 n m.+1 U hU T hT).
Local Notation muBT:=(@NormalisedCurrent.measure R h2 n m U hU (bd T) hBT).

(** Source for [current_slice_radial_Q]: this is the exact signed Q(f)
    in p. 395, namely (boundary T) contracted f minus boundary(T
    contracted f), through original measurable zero-form contractions. *)
Definition current_slice_radial_Q (f:UT U->R)
    (hfBT:is_locally_summable_current_field hNY muBT
      (fun x=>@zero_form R X R^o (f x)))
    (hfT:is_locally_summable_current_field hNY muT
      (fun x=>@zero_form R X R^o (f x))):C m:=
  @current_measurable_contraction R h2 n 0%N m U hU (bd T) hBT
    (fun x=>@zero_form R X R^o (f x)) hfBT-
  bd (@current_measurable_contraction R h2 n 0%N m.+1 U hU T hT
    (fun x=>@zero_form R X R^o (f x)) hfT).

(** Source for [current_slice_radial_Q_support]: every Q(f) is supported
    in the support of T. *)
Theorem current_slice_radial_Q_support (f:UT U->R)
    (hfBT:is_locally_summable_current_field hNY muBT
      (fun x=>@zero_form R X R^o (f x)))
    (hfT:is_locally_summable_current_field hNY muT
      (fun x=>@zero_form R X R^o (f x))):
  @current_support R h2 n U hU m (@current_slice_radial_Q f hfBT hfT) `<=`
  @current_support R h2 n U hU m.+1 T.
Proof.
pose A:=@current_measurable_contraction R h2 n 0%N m U hU (bd T) hBT
  (fun x=>@zero_form R X R^o (f x)) hfBT.
pose Z:=@current_measurable_contraction R h2 n 0%N m.+1 U hU T hT
  (fun x=>@zero_form R X R^o (f x)) hfT.
have hA:@current_support R h2 n U hU m A `<=`
    @current_support R h2 n U hU m (bd T).
  exact:(@current_measurable_multiplier_support_subset R h2 n m m U hU Y NY hNY
    (@current_form_separable R h2 n 0%N)
    (@current_density_form_contraction R h2 n 0%N m)
    (@current_density_form_contraction_bounded R h2 n 0%N m)
    (bd T) hBT (fun x=>@zero_form R X R^o (f x)) hfBT).
have hZ:@current_support R h2 n U hU m.+1 Z `<=`
    @current_support R h2 n U hU m.+1 T.
  exact:(@current_measurable_multiplier_support_subset R h2 n m.+1 m.+1 U hU Y NY hNY
    (@current_form_separable R h2 n 0%N)
    (@current_density_form_contraction R h2 n 0%N m.+1)
    (@current_density_form_contraction_bounded R h2 n 0%N m.+1)
    T hT (fun x=>@zero_form R X R^o (f x)) hfT).
have hValue:(@current_slice_radial_Q f hfBT hfT)= 1*:A+(-bd Z) by rewrite scale1r.
move=>x hx;rewrite hValue in hx.
case:(@current_support_linear_union R h2 n m U hU 1 A (-bd Z) x hx)=>hSide.
- exact:(@current_boundary_support_subset R h2 n m U hU T x (hA x hSide)).
- rewrite current_support_negate in hSide.
  have hInZ:@current_support R h2 n U hU m.+1 Z x:=
    @current_boundary_support_subset R h2 n m U hU Z x hSide.
  exact:hZ x hInZ.
Qed.

Variable K:smooth_compact_set hNX U.
Hypothesis hTK:@current_support R h2 n U hU m.+1 T `<=` smooth_compact_carrier K.

(** Source for [current_slice_radial_Q_flat_error]: if f-f0 is bounded by
    one and supported in B, the exact flat error of Q(f)-Q(f0) is
    ||boundary T||(B)+||T||(B), with no extra coefficient. *)
Theorem current_slice_radial_Q_flat_error
    (B:set (UT U)) (hBB:measure_measurable muBT B)
    (hBTSet:measure_measurable muT B)
    (f f0:UT U->R)
    (hfBT:is_locally_summable_current_field hNY muBT
      (fun x=>@zero_form R X R^o (f x)))
    (hf0BT:is_locally_summable_current_field hNY muBT
      (fun x=>@zero_form R X R^o (f0 x)))
    (hfT:is_locally_summable_current_field hNY muT
      (fun x=>@zero_form R X R^o (f x)))
    (hf0T:is_locally_summable_current_field hNY muT
      (fun x=>@zero_form R X R^o (f0 x))):
  (forall x,B x->`|f x-f0 x|<=1)->
  (forall x,~B x->f x-f0 x=0)->
  (@current_flat_norm R h2 n m U hU K
    ((@current_slice_radial_Q f hfBT hfT)-(@current_slice_radial_Q f0 hf0BT hf0T))
    <=muBT B+muT B)%E.
Proof.
move=>hBound hOff.
pose g:=fun x=>@zero_form R X R^o (f x)-@zero_form R X R^o (f0 x).
pose Z:=@current_measurable_contraction R h2 n 0%N m.+1 U hU T hT g.
have hmBT:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU (bd T) hBT)).
have hrBT:=distribution_representation_radon
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU (bd T) hBT)).
have hmT:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m.+1 U hU T hT)).
have hrT:=distribution_representation_radon
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m.+1 U hU T hT)).
have hDiffBT:is_locally_summable_current_field hNY muBT g.
  exact:(@current_slice_unit_zero_form_difference_locally_summable
    R h2 n U B f f0 hBound hOff muBT hmBT hrBT hfBT hf0BT).
have hDiffT:is_locally_summable_current_field hNY muT g.
  exact:(@current_slice_unit_zero_form_difference_locally_summable
    R h2 n U B f f0 hBound hOff muT hmT hrT hfT hf0T).
have hValue x:g x=@zero_form R X R^o (f x-f0 x) by rewrite /g -linearB.
have hGB x:B x->NY (g x)<=1.
  move=>hx;rewrite hValue.
  change (@current_form_comass R h2 n 0%N
    (@current_scalar_zero_form R n (f x-f0 x))<=1).
  rewrite current_zero_form_coefficient_norm current_scalar_zero_form_inverse.
  exact:hBound x hx.
have hGOff x:~B x->g x=0.
  move=>hx;by rewrite hValue (hOff x hx) linear0.
have hMassBT0:=@current_zero_form_measurable_contraction_mass_bound
  R h2 n m U hU (bd T) hBT g hDiffBT B hBB 1 hGB hGOff.
have hMassT0:=@current_zero_form_measurable_contraction_mass_bound
  R h2 n m.+1 U hU T hT g hDiffT B hBTSet 1 hGB hGOff.
rewrite !mul1e in hMassBT0 hMassT0.
have hSupportZ:@current_support R h2 n U hU m.+1 (Z hDiffT) `<=`
    smooth_compact_carrier K.
  move=>x hx;apply:hTK.
  exact:(@current_measurable_multiplier_support_subset R h2 n m.+1 m.+1 U hU Y NY hNY
    (@current_form_separable R h2 n 0%N)
    (@current_density_form_contraction R h2 n 0%N m.+1)
    (@current_density_form_contraction_bounded R h2 n 0%N m.+1)
    T hT g hDiffT x hx).
have hSupportD:@current_support R h2 n U hU m
    ((@current_slice_radial_Q f hfBT hfT)-(@current_slice_radial_Q f0 hf0BT hf0T)) `<=`
    smooth_compact_carrier K.
  have hQf:=@current_slice_radial_Q_support f hfBT hfT.
  have hQ0:=@current_slice_radial_Q_support f0 hf0BT hf0T.
  have hLinear:=@current_support_linear_subset R h2 n m U hU K (-1)
    (@current_slice_radial_Q f0 hf0BT hf0T) (@current_slice_radial_Q f hfBT hfT)
    (fun x hx=>hTK (hQ0 x hx)) (fun x hx=>hTK (hQf x hx)).
  by rewrite scaleN1r addrC in hLinear.
have hBTIdentity:=@current_zero_form_measurable_contraction_subtract
  R h2 n m U hU (bd T) hBT
  (fun x=>@zero_form R X R^o (f x))
  (fun x=>@zero_form R X R^o (f0 x)) hfBT hf0BT hDiffBT.
have hTIdentity:=@current_zero_form_measurable_contraction_subtract
  R h2 n m.+1 U hU T hT
  (fun x=>@zero_form R X R^o (f x))
  (fun x=>@zero_form R X R^o (f0 x)) hfT hf0T hDiffT.
pose A:=@current_measurable_contraction R h2 n 0%N m U hU (bd T) hBT
  (fun x=>@zero_form R X R^o (f x)) hfBT.
pose A0:=@current_measurable_contraction R h2 n 0%N m U hU (bd T) hBT
  (fun x=>@zero_form R X R^o (f0 x)) hf0BT.
pose Y:=@current_measurable_contraction R h2 n 0%N m.+1 U hU T hT
  (fun x=>@zero_form R X R^o (f x)) hfT.
pose Y0:=@current_measurable_contraction R h2 n 0%N m.+1 U hU T hT
  (fun x=>@zero_form R X R^o (f0 x)) hf0T.
have hDifference (x y z w:C m):(x-y)-(z-w)=(x-z)-(y-w).
  by rewrite !opprB (addrACA x (-y) w (-z))
    (addrACA x (-z) w (-y)) [(-y)+(-z)]addrC.
have hBoundaryExpansion:bd (Z hDiffT)=bd Y-bd Y0.
  by rewrite /Z hTIdentity linearB.
have hResidualTwo:(@current_slice_radial_Q f hfBT hfT)-(@current_slice_radial_Q f0 hf0BT hf0T)=
    @current_measurable_contraction R h2 n 0%N m U hU (bd T) hBT g hDiffBT-
      bd (Z hDiffT).
  rewrite /current_slice_radial_Q hBTIdentity hBoundaryExpansion.
  apply:hDifference.
have hResidual:(@current_slice_radial_Q f hfBT hfT)-(@current_slice_radial_Q f0 hf0BT hf0T)-
    bd (-Z hDiffT)=
  @current_measurable_contraction R h2 n 0%N m U hU (bd T) hBT g hDiffBT.
  rewrite hResidualTwo linearN opprK subrK.
all: try done.
case:(ltP (muBT B+muT B) (+oo)%E)=>hFinite;last exact:le_trans (leey (@current_flat_norm R h2 n m U hU K
    ((@current_slice_radial_Q f hfBT hfT)-(@current_slice_radial_Q f0 hf0BT hf0T)))) hFinite.
have hFiniteT:(muT B< +oo)%E.
  exact:le_lt_trans (leeDr _ (measure_nonnegative hmBT B)) hFinite.
have hFiniteZ:(@CurrentMass.value R h2 n m.+1 U hU (Z hDiffT)< +oo)%E.
  exact:le_lt_trans hMassT0 hFiniteT.
have hMassNeg:=@current_finite_mass_negate R h2 n m.+1 U hU (Z hDiffT) hFiniteZ.
have hCost:=@current_flat_decomposition_lower_bound R h2 n m U hU K
  ((@current_slice_radial_Q f hfBT hfT)-(@current_slice_radial_Q f0 hf0BT hf0T))
  (-Z hDiffT) hSupportD.
have hSupportNeg:@current_support R h2 n U hU m.+1 (-Z hDiffT) `<=`
    smooth_compact_carrier K.
  by rewrite current_support_negate.
specialize (hCost hSupportNeg).
rewrite hResidual hMassNeg in hCost.
exact:le_trans hCost (leeD hMassBT0 hMassT0).
Qed.

End CurrentSliceRadialQ.

Section ExtendedZeroLimitSupport.
Variable R:realType.

(** Source for [extended_order_limit_zero_add]: addition is continuous at
    zero on nonnegative, pointwise-finite extended-real sequences. *)
Lemma extended_order_limit_zero_add (u v:nat->\bar R):
  (forall i,(0<=u i)%E)->(forall i,(0<=v i)%E)->
  (forall i,(u i< +oo)%E)->(forall i,(v i< +oo)%E)->
  extended_order_limit u 0->extended_order_limit v 0->
  extended_order_limit (fun i=>u i+v i) 0.
Proof.
move=>hu hv hFinU hFinV hLimitU hLimitV;split.
- move=>a ha;exists 0%N=>i _;exact:lt_le_trans ha (adde_ge0 (hu i) (hv i)).
- move=>b hb;case:b hb=>[b| |]hb;last first.
  + by move:hb;rewrite ltNge leNye.
  + exists 0%N=>i _;exact:lte_add_pinfty (hFinU i) (hFinV i).
  have hbR:(0<b)%R by move:hb;rewrite lte_fin.
  have hHalf:(0<b/2)%R by rewrite divr_gt0 // ltr0n.
  have hHalfE:(0<(b/2)%R%:E)%E by rewrite lte_fin.
  have [N hN]:=hLimitU.2 _ hHalfE.
  have [M hM]:=hLimitV.2 _ hHalfE.
  exists (maxn N M)=>i hi.
  have hU:=hN i (leq_trans (leq_maxl _ _) hi).
  have hV:=hM i (leq_trans (leq_maxr _ _) hi).
  have hSum:=lteD hU hV.
  have hDouble:b/2+b/2=b by lra.
  by rewrite -EFinD hDouble in hSum.
Qed.

(** Source for [extended_order_limit_zero_of_le]: an order squeeze at
    zero for extended-real sequences. *)
Lemma extended_order_limit_zero_of_le (u v:nat->\bar R):
  (forall i,(0<=u i)%E)->(forall i,(u i< +oo)%E)->
  (forall i,(u i<=v i)%E)->
  extended_order_limit v 0->extended_order_limit u 0.
Proof.
move=>hu hFinU huv hLimit;split.
- move=>a ha;exists 0%N=>i _;exact:lt_le_trans ha (hu i).
- move=>b hb;case:b hb=>[b| |]hb;last first.
  + by move:hb;rewrite ltNge leNye.
  + exists 0%N=>i _;exact:hFinU i.
  have [N hN]:=hLimit.2 _ hb;exists N=>i hi.
  exact:le_lt_trans (huv i) (hN i hi).
Qed.
End ExtendedZeroLimitSupport.

Section StrictSuperlevelIdentity.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation UT:=(current_domain R n).
Local Notation hNY:=(@current_form_comass_real_norm R h2 n 0%N).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation C:=(fun d=>@current_space R h2 n U hU d).
Variable u:X->R.
Hypothesis hu:continuous (u:real_norm_metric_space hNX->real_line_metric R).
Variable T:C m.+1.
Variable hT:@is_integration_representable_current R h2 n m.+1 U hU T.
Variable hBT:@is_integration_representable_current R h2 n m U hU
  (@current_boundary R h2 n m U hU T).
Variable r:R.
Local Notation A:=(@current_slice_strict_superlevel R n U u r).
Local Notation chi:=(@CharacteristicFunction.value R (UT U) A).

(** Source for [current_slice_radial_Q_strict_superlevel]: the literal
    strict-superlevel characteristic Q is exactly the literal plus slice,
    with the same arbitrary current-representation witnesses. *)
Theorem current_slice_radial_Q_strict_superlevel
    (h0BT:is_locally_summable_current_field hNY
      (@NormalisedCurrent.measure R h2 n m U hU
        (@current_boundary R h2 n m U hU T) hBT)
      (fun x=>@zero_form R X R^o (chi x)))
    (h0T:is_locally_summable_current_field hNY
      (@NormalisedCurrent.measure R h2 n m.+1 U hU T hT)
      (fun x=>@zero_form R X R^o (chi x))):
  @current_slice_radial_Q R h2 n m U hU T hT hBT
    (fun x=>chi x) h0BT h0T=
  @current_slice_plus R h2 n m U hU u hu T hT hBT r.
Proof.
have hCharBT:=@current_characteristic_contraction_restriction R h2 n m U hU
  (@current_boundary R h2 n m U hU T) hBT A
  (@current_slice_strict_superlevel_measurable R h2 n U hU u hu m
    (@current_boundary R h2 n m U hU T) hBT r)
  (fun x=>@zero_form R X R^o (chi x)) h0BT (fun x=>refl_equal _).
have hCharT:=@current_characteristic_contraction_restriction R h2 n m.+1 U hU T hT A
  (@current_slice_strict_superlevel_measurable R h2 n U hU u hu m.+1 T hT r)
  (fun x=>@zero_form R X R^o (chi x)) h0T (fun x=>refl_equal _).
by rewrite /current_slice_radial_Q /current_slice_plus hCharBT hCharT.
Qed.
End StrictSuperlevelIdentity.

Section NormalSliceFlatRadiusError.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation UT:=(current_domain R n).
Local Notation hNY:=(@current_form_comass_real_norm R h2 n 0%N).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation C:=(fun d=>@current_space R h2 n U hU d).
Variable u:X->R.
Hypothesis hu:continuous (u:real_norm_metric_space hNX->real_line_metric R).
Variable T:C m.+1.
Hypothesis hNormal:@is_normal_current R h2 n U hU m.+1 T.
Local Notation hT:=(hNormal.1.1).
Local Notation hBT:=(hNormal.1.2).
Local Notation bd:=(@current_boundary R h2 n m U hU).
Local Notation muT:=(@NormalisedCurrent.measure R h2 n m.+1 U hU T hT).
Local Notation muBT:=(@NormalisedCurrent.measure R h2 n m U hU (bd T) hBT).
Variable r:R.
Local Notation A:=(@current_slice_strict_superlevel R n U u r).
Local Notation chi:=(@CharacteristicFunction.value R (UT U) A).
Local Notation K:=(@Build_smooth_compact_set R X NX hNX U
  (@current_support R h2 n U hU m.+1 T) (fun x hx=>hx.1) hNormal.2).
Local Notation slice:=(@current_slice_plus R h2 n m U hU u hu T hT hBT r).

(** Source for [current_slice_normal_flat_radius_error]: the exact flat
    estimate before the printed limit as h tends to zero from the right.
    The compact index is the canonical normal support compact. *)
Theorem current_slice_normal_flat_radius_error
    (B:set (UT U)) (hBB:measure_measurable muBT B)
    (hBTSet:measure_measurable muT B)
    (f:UT U->R)
    (hfBT:is_locally_summable_current_field hNY muBT
      (fun x=>@zero_form R X R^o (f x)))
    (hfT:is_locally_summable_current_field hNY muT
      (fun x=>@zero_form R X R^o (f x))):
  (forall x,B x->`|f x-chi x|<=1)->
  (forall x,~B x->f x-chi x=0)->
  (@current_flat_norm R h2 n m U hU K
    (@current_slice_radial_Q R h2 n m U hU T hT hBT f hfBT hfT-slice)
    <=muBT B+muT B)%E.
Proof.
move=>hBound hOff.
have hmBT:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU (bd T) hBT)).
have hrBT:=distribution_representation_radon
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU (bd T) hBT)).
have hmT:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m.+1 U hU T hT)).
have hrT:=distribution_representation_radon
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m.+1 U hU T hT)).
pose h0BT:=@current_slice_zero_form_characteristic_locally_summable
  R h2 n U muBT hmBT hrBT A
  (@current_slice_strict_superlevel_measurable R h2 n U hU u hu m (bd T) hBT r).
pose h0T:=@current_slice_zero_form_characteristic_locally_summable
  R h2 n U muT hmT hrT A
  (@current_slice_strict_superlevel_measurable R h2 n U hU u hu m.+1 T hT r).
have hQ0:=@current_slice_radial_Q_strict_superlevel
  R h2 n m U hU u hu T hT hBT r h0BT h0T.
have hTK:@current_support R h2 n U hU m.+1 T `<=` smooth_compact_carrier K
  by move=>x hx;exact:hx.
have hError:=@current_slice_radial_Q_flat_error R h2 n m U hU T hT hBT K hTK
  B hBB hBTSet f (fun x=>chi x) hfBT h0BT hfT h0T hBound hOff.
by rewrite hQ0 in hError.
Qed.

Variable Bs:nat->set (UT U).
Variable fs:nat->UT U->R.
Hypothesis hBsBT:forall i,measure_measurable muBT (Bs i).
Hypothesis hBsT:forall i,measure_measurable muT (Bs i).
Hypothesis hfsBT:forall i,is_locally_summable_current_field hNY muBT
  (fun x=>@zero_form R X R^o (fs i x)).
Hypothesis hfsT:forall i,is_locally_summable_current_field hNY muT
  (fun x=>@zero_form R X R^o (fs i x)).
Hypothesis hErrorBound:forall i x,Bs i x->`|fs i x-chi x|<=1.
Hypothesis hErrorOff:forall i x,~Bs i x->fs i x-chi x=0.
Hypothesis hLimitBT:extended_order_limit (fun i=>muBT (Bs i)) 0.
Hypothesis hLimitT:extended_order_limit (fun i=>muT (Bs i)) 0.
Local Notation error:=(fun i=>@current_flat_norm R h2 n m U hU K
  (@current_slice_radial_Q R h2 n m U hU T hT hBT (fs i) (hfsBT i) (hfsT i)-slice)).

(** Source for [current_slice_normal_flat_radius_error_sequence]: arbitrary
    bands whose two variations tend to zero give an extended-real zero
    limit of the exact flat errors.  No monotonicity of the bands is used. *)
Theorem current_slice_normal_flat_radius_error_sequence:
  extended_order_limit error 0.
Proof.
have hmBT:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU (bd T) hBT)).
have hmT:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m.+1 U hU T hT)).
have hNormalFinite:=@normal_current_finite_normal_mass R h2 n U hU m.+1 T hNormal.
have hTotalT:(@CurrentMass.value R h2 n m.+1 U hU T< +oo)%E.
  exact:le_lt_trans (leeDl _ (@current_mass_nonnegative R h2 n m U hU (bd T)))
    hNormalFinite.
have hTotalBT:(@CurrentMass.value R h2 n m U hU (bd T)< +oo)%E.
  exact:le_lt_trans (leeDr _ (@current_mass_nonnegative R h2 n m.+1 U hU T))
    hNormalFinite.
have hFinBT i:(muBT (Bs i)< +oo)%E.
  have hLe:(muBT (Bs i)<=muBT setT)%E.
    exact:(@measure_mono R (UT U) muBT hmBT _ _ (fun x _=>Logic.I)).
  rewrite -(@current_represented_mass_total R h2 n m U hU (bd T) hBT) in hLe.
  exact:le_lt_trans hLe hTotalBT.
have hFinT i:(muT (Bs i)< +oo)%E.
  have hLe:(muT (Bs i)<=muT setT)%E.
    exact:(@measure_mono R (UT U) muT hmT _ _ (fun x _=>Logic.I)).
  rewrite -(@current_represented_mass_total R h2 n m.+1 U hU T hT) in hLe.
  exact:le_lt_trans hLe hTotalT.
have hBound i:(error i<=muBT (Bs i)+muT (Bs i))%E.
  apply:(@current_slice_normal_flat_radius_error (Bs i) (hBsBT i) (hBsT i) (fs i)).
  - exact:hErrorBound i.
  - exact:hErrorOff i.
have hSum:extended_order_limit (fun i=>muBT (Bs i)+muT (Bs i)) 0.
  exact:(@extended_order_limit_zero_add R _ _
    (fun i=>measure_nonnegative hmBT _) (fun i=>measure_nonnegative hmT _)
    hFinBT hFinT hLimitBT hLimitT).
have hFlatFinite i:(error i< +oo)%E.
  exact:le_lt_trans (hBound i) (lte_add_pinfty (hFinBT i) (hFinT i)).
exact:(@extended_order_limit_zero_of_le R error
  (fun i=>muBT (Bs i)+muT (Bs i))
  (fun i=>@current_flat_dual_nonnegative R h2 n m U hU K
    (@current_value R h2 n U hU m
      (@current_slice_radial_Q R h2 n m U hU T hT hBT (fs i) (hfsBT i) (hfsT i)-slice)))
  hFlatFinite hBound hSum).
Qed.

(** Source for [current_slice_normal_flat_radius_error_limit_weak]:
    the same arbitrary-band zero limits make Q(f_i) converge weakly to
    the literal plus slice, through the original flat-sequence theorem. *)
Theorem current_slice_normal_flat_radius_error_limit_weak:
  @is_current_weak_sequence_limit R h2 n m U hU
    (fun i=>@current_slice_radial_Q R h2 n m U hU T hT hBT
      (fs i) (hfsBT i) (hfsT i)) slice.
Proof.
apply:(@current_flat_sequence_limit_weak R h2 n m U hU K).
move=>epsilon hEpsilon.
pose hError:=@current_slice_normal_flat_radius_error_sequence.
have hPositive:(0<epsilon%:E)%E by rewrite lte_fin.
have [N hN]:=hError.2 _ hPositive.
exists N=>i hi.
have hSmall:=hN i hi.
have hFinite:(@current_flat_norm R h2 n m U hU K
    (@current_slice_radial_Q R h2 n m U hU T hT hBT
      (fs i) (hfsBT i) (hfsT i)-slice)< +oo)%E.
  exact:lt_trans hSmall (ltry epsilon).
have hNeg:=@current_flat_finite_negate R h2 n m U hU K
  (@current_slice_radial_Q R h2 n m U hU T hT hBT
    (fs i) (hfsBT i) (hfsT i)-slice) hFinite.
rewrite opprB in hNeg;by rewrite hNeg.
Qed.
End NormalSliceFlatRadiusError.
