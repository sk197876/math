(** Federer (1969), 4.1.31, p. 391:
    exchanging the two original half-boxes
    reverses the local boundary sign.
    Their characteristic currents sum to
    E^n on W, since their
    omitted middle hyperplane is Lebesgue
    null. Reuse the original finite
    real integral arithmetic and null
    replacement laws. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureSplit
  Hom TensorUP Bilinear RealNormUP NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct ExteriorGrading FiniteExteriorPowers AlternatingForms AlternatingPairing
  CurrentSpaces CurrentEvaluation CurrentPointEvaluation CurrentTestOutside CurrentBoundary
  CurrentCoefficientNorms OpenEuclideanCharacteristicCurrent CurrentOpenConstantDensity
  OpenEuclideanFundamentalBoundary OpenEuclideanCharacteristicLocalEquality
  EuclideanLebesgueDimensions EuclideanCoordinateHyperplaneNull EuclideanDistributionMeasureContext
  SmoothFunctionSpaceUP SmoothTestEvaluation MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralAlmostEquality
  MeasureSubsetIntegral PartialFunctionUP SummableRealFunctionUP SummableRealArithmetic
  RealSubsetIntegralGraph RealSubsetCharacteristicIntegral CharacteristicFunctionUP
  CharacteristicFunctionSealed GaussGreenHalfBoxUP GaussGreenHalfBoxGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section HalfBoxComplement.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable j : nat.
Local Notation X := (R_n R j.+1).
Local Notation W := (@gauss_green_unit_cube R j.+1).
Local Notation P := (@gauss_green_positive_half_box R j).
Local Notation N := (@gauss_green_negative_half_box R j).
Local Notation hW := (@gauss_green_unit_cube_interior R j.+1).
Local Notation Leb := (@euclidean_lebesgue_measure R j.+1).
Local Notation hP := (@euclidean_distribution_measure_open R j.+1 P
  (@gauss_green_half_boxes_open R j).1).
Local Notation hN := (@euclidean_distribution_measure_open R j.+1 N
  (@gauss_green_half_boxes_open R j).2).
Local Notation CP := (@open_euclidean_characteristic_current R h2 j.+1 W hW P hP).
Local Notation CN := (@open_euclidean_characteristic_current R h2 j.+1 W hW N hN).
Local Notation E := (@euclidean_fundamental_current_open R h2 j.+1 W hW).
Local Notation value := (@current_value R h2 j.+1 W hW j.+1).

(** Source for [gauss_green_half_box_current_sum]: the
    two original open half-box currents
    sum to the Euclidean current
    on W; the omitted hyperplane
    is null. This supports either
    side choice in 4.1.31,
    p. 391. *)
Theorem gauss_green_half_box_current_sum : CP+CN=E.
Proof.
apply: current_values_extensional=> phi.
pose F x := pairing (e_lambda (@coordinate_basis R j.+1) (ord_tuple j.+1))
  (@current_test_value R h2 j.+1 W hW j.+1 phi x).
pose p := @CharacteristicFunction.value R X P.
pose n := @CharacteristicFunction.value R X N.
pose G x := p x*F x+n x*F x.
have hp := @CharacteristicFunction.laws R X P.
have hn := @CharacteristicFunction.laws R X N.
have hIP := @open_euclidean_characteristic_current_action R h2 j.+1 W hW P hP phi.
have hIN := @open_euclidean_characteristic_current_action R h2 j.+1 W hW N hN phi.
have hPFull := (@real_subset_characteristic_integral R X Leb P p F
  (value CP phi)%:E hp).1 hIP.
have hNFull := (@real_subset_characteristic_integral R X Leb N n F
  (value CN phi)%:E hn).1 hIN.
have hSum := @real_total_integral_add R X Leb (euclidean_lebesgue_is_measure R j.+1)
  (fun x=>p x*F x) (fun x=>n x*F x) (value CP phi) (value CN phi) hPFull hNFull.
have hEqual (x:X) : x ord0!=0 -> G x=F x.
  move=> hDifferent; case: (pselect (W x))=> hWx.
  - case: (ltgtP (x ord0) 0)=> [hMinus|hPlus|hZero].
    + have hNx : N x by split.
      have hNotP : ~P x by move=> [_ h]; have := lt_trans h hMinus; by rewrite ltxx.
      by rewrite /G /p /n (characteristic_off_set hp hNotP)
        (characteristic_on_set hn hNx) mul0r mul1r add0r.
    + have hPx : P x by split.
      have hNotN : ~N x by move=> [_ h]; have := lt_trans hPlus h; by rewrite ltxx.
      by rewrite /G /p /n (characteristic_on_set hp hPx)
        (characteristic_off_set hn hNotN) mul1r mul0r addr0.
    + by rewrite hZero eqxx in hDifferent.
  - have hZero : F x=0.
      have hTest := @current_test_value_outside R h2 j.+1 j.+1 W hW phi x hWx.
      by rewrite /F hTest (bil0r (@pairing_bilinear R X R^o j.+1)).
    by rewrite /G hZero !mulr0 addr0.
have hAE : measure_almost_equal Leb (real_total_integrand G) (real_total_integrand F).
  apply: (measure_null_subset (euclidean_lebesgue_is_measure R j.+1) _
    (@euclidean_coordinate_hyperplane_null R j.+1 ord0 0)).
  move=> x hBad; apply: contrapT=> hDifferent.
  apply: hBad; exists (F x)%:E; split; apply/real_total_integrand_graph;
    last reflexivity.
  have hNe : x ord0!=0 by apply/eqP.
  by rewrite hEqual.
have hFullSum := @measure_integral_almost_equal R X Leb (euclidean_lebesgue_is_measure R j.+1)
  (real_total_integrand G) (real_total_integrand F) _ hSum hAE.
have hWholeMeas := measure_measurable_whole (euclidean_lebesgue_is_measure R j.+1).
have hE := @open_euclidean_characteristic_current_action R h2 j.+1 W hW setT hWholeMeas phi.
have hWholeCurrent := @open_euclidean_characteristic_whole_on_domain R h2 j.+1
  W hW setT hWholeMeas (fun _ _=>Logic.I).
rewrite hWholeCurrent in hE.
have hEFull := (@real_subset_integral_total R X Leb setT F F
  (value E phi)%:E (fun _ _=>erefl) (fun x hx=>False_ind _ (hx Logic.I))).1 hE.
have hValues := EFin_inj (measure_integral_unique hFullSum hEFull).
rewrite -hValues.
change (@current_point_evaluation R h2 j.+1 j.+1 W hW phi (CP+CN)=
  @current_point_evaluation R h2 j.+1 j.+1 W hW phi CP+
  @current_point_evaluation R h2 j.+1 j.+1 W hW phi CN).
exact: (linD (hom_linear (@current_point_evaluation R h2 j.+1 j.+1 W hW phi)) CP CN).
Qed.

(** Source for [gauss_green_negative_half_boundary]:
    the reversed side choice has
    the opposite boundary, as used
    for the original sign r=+1
    or -1 in 4.1.31,
    p. 391. Both are actual
    boundaries on the same original
    open cube. *)
Theorem gauss_green_negative_half_boundary :
  @current_boundary R h2 j.+1 j W hW CN=
    -@current_boundary R h2 j.+1 j W hW CP.
Proof.
pose d := @current_boundary R h2 j.+1 j W hW.
have hSum := congr1 d gauss_green_half_box_current_sum.
rewrite (linD (hom_linear d)) euclidean_fundamental_current_open_boundary_zero in hSum.
have hSubtract := congr1 (fun T=>T-d CP) hSum.
by rewrite (addrC (d CP) (d CN)) addrK sub0r in hSubtract.
Qed.
End HalfBoxComplement.
