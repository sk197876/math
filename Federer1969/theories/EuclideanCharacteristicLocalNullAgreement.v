(** Federer (1969), 4.1.31, p. 391:
    if both local half-boxes lay
    in A, the Euclidean current
    restricted to A would agree
    with E on W. The
    omitted middle hyperplane is Lebesgue
    null. This local implication uses
    the original characteristic-current integrals. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct ExteriorGrading FiniteExteriorPowers
  AlternatingForms AlternatingPairing PairingLinear CurrentCoefficientNorms
  CurrentSpaces CurrentSupportGeometry SmoothFunctionSpaceUP SmoothFunctionSupport
  SmoothTestSpaces CurrentDensityAction CurrentCharacteristicDensity
  EuclideanCharacteristicCurrent EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralAlmostEquality
  MeasureIntegralUniqueness SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [euclidean_characteristic_current_local_null_agreement]:
    the local null-complement argument of
    4.1.31, p. 391.
    The original measurable sets may
    be unbounded and have infinite
    measure. Only their agreement off
    one actual null set near
    the original test support is used. *)
Theorem euclidean_characteristic_current_local_null_agreement
    (R : realType) (h2 : (1+1:R)!=0) n
    (A B W N : set (R_n R n))
    (hA : measure_measurable (@euclidean_lebesgue_measure R n) A)
    (hB : measure_measurable (@euclidean_lebesgue_measure R n) B) :
  @euclidean_lebesgue_measure R n N=0%E ->
  (forall x,W x->~N x->(A x<->B x)) ->
  forall phi : @current_test_space R h2 n (fun _=>True)
    (fun x (_ : True)=>norm_full_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) x) n,
    @current_test_support R h2 n n (fun _=>True)
      (fun x (_ : True)=>norm_full_domain_interior
        (inner_norm (@euclidean_inner_productP R n)) x) phi `<=` W ->
    @current_value R h2 n (fun _=>True)
      (fun x (_ : True)=>norm_full_domain_interior
        (inner_norm (@euclidean_inner_productP R n)) x) n
      (@euclidean_characteristic_current R h2 n A hA) phi=
    @current_value R h2 n (fun _=>True)
      (fun x (_ : True)=>norm_full_domain_interior
        (inner_norm (@euclidean_inner_productP R n)) x) n
      (@euclidean_characteristic_current R h2 n B hB) phi.
Proof.
move=> hNull hAgree phi hSupport.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose Full := (fun _ : X=>True).
pose hFull := (fun (x : X) (_ : True)=>norm_full_domain_interior NX x).
pose Leb := @euclidean_lebesgue_measure R n.
pose hLeb := euclidean_lebesgue_is_measure R n.
pose top := e_lambda (@coordinate_basis R n) (ord_tuple n).
pose a := @CharacteristicFunction.value R X A.
pose b := @CharacteristicFunction.value R X B.
pose hScalarA := @CharacteristicFunction.laws R X A.
pose hScalarB := @CharacteristicFunction.laws R X B.
pose value := @current_test_value R h2 n Full hFull n phi.
have hActionA := @current_characteristic_density_action R h2 n n Leb hLeb
  (@euclidean_distribution_measure_borel R n)
  (@euclidean_distribution_measure_compact_finite R n) A hA top phi.
have hActionB := @current_characteristic_density_action R h2 n n Leb hLeb
  (@euclidean_distribution_measure_borel R n)
  (@euclidean_distribution_measure_compact_finite R n) B hB top phi.
have hConull : measure_almost_everywhere Leb (~` N).
  by rewrite /measure_almost_everywhere setCK.
have hPairing : measure_almost_equal Leb
    (real_total_integrand (fun x=>pairing (a x*:top) (value x)))
    (real_total_integrand (fun x=>pairing (b x*:top) (value x))).
  apply: (@measure_almost_everywhere_mono R X Leb hLeb (~` N) _ _ hConull)=> x hNotN.
  have hValue : pairing (a x*:top) (value x)=pairing (b x*:top) (value x).
    case: (pselect (W x))=> hW.
    - have hSets := @hAgree x hW hNotN.
      have hScalars : a x=b x.
        rewrite /a /b.
        case: (pselect (A x))=> hAX.
        + by rewrite (characteristic_on_set hScalarA hAX)
            (characteristic_on_set hScalarB (hSets.1 hAX)).
        + have hNotB : ~B x by move=> hBX; exact: hAX (hSets.2 hBX).
          by rewrite (characteristic_off_set hScalarA hAX)
            (characteristic_off_set hScalarB hNotB).
      by rewrite hScalars.
    - have hZero : value x=0.
        apply: contrapT=> hNonzero; apply: hW; apply: hSupport.
        exact: (@smooth_function_nonzero_in_support R X (A_m X R^o n) NX hNX Full
          (@current_test_space R h2 n Full hFull n)
          (@current_test_value R h2 n Full hFull n) phi x Logic.I hNonzero).
      by rewrite hZero !(bil0r (@pairing_bilinear R X R^o n)).
  exists (pairing (a x*:top) (value x))%:E; split;
    apply/real_total_integrand_graph; first reflexivity.
  by rewrite hValue.
have hIntegral := measure_integral_almost_equal hLeb hActionA hPairing.
exact: EFin_inj (measure_integral_unique hIntegral hActionB).
Qed.
