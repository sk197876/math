(** Degree-zero endpoint check for Federer (1969),
    4.1.28(3), p. 385. The existing actual
    negative unit point is rectifiable and compact,
    but cannot be approximated in MASS by unsigned
    R^0 charts. One fixed actual nonnegative unit
    test detects the error of every approximate chart.
    This is a supporting endpoint qualification of
    the printed all-degree equivalence. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ZeroDimensionalCoefficients AlternatingForms AlternatingZero
  CurrentSpaces CurrentPointEvaluation CurrentDirac DiracCurrentBounds CurrentZeroCovectorMaps
  CurrentMassSealed CurrentMassFiniteAlgebra CurrentGlobalComassSealed CurrentGlobalComassBound
  SmoothCompactSet IntegralCurrentClassesUP RectifiableCurrentCharacterisationUP
  RectifiableZeroNegativePoint UnsignedCurrentChartUP UnsignedZeroChartPositive
  CurrentFlatLipschitzPushforwardSealed LipschitzUP LipschitzBasic
  OpenEuclideanCharacteristicCurrent.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [rectifiable_zero_negative_point_not_single_chart]:
    the actual mass-approximation obstruction for the
    literal degree-zero condition (3) of 4.1.28,
    p. 385. Rectifiability and compactness reuse the
    existing negative-point endpoint. No approximate chart
    is asserted to equal the input current. *)
Theorem rectifiable_zero_negative_point_not_single_chart
    (R : realType) (h2 : (1+1:R)!=0) :
  let X := R_n R 0%N in
  let U := fun _ : X => True in
  let hU := fun (x : X) (_ : True) => norm_full_domain_interior
    (inner_norm (@euclidean_inner_productP R 0%N)) x in
  let P := @dirac_current R h2 0%N U hU 0 in
  @is_rectifiable_current R h2 0%N U hU 0%N (-P) /\
  @compact (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R 0%N)))
    (@current_support R h2 0%N U hU 0%N (-P)) /\
  ~@is_single_chart_mass_approximable_current R h2 0%N 0%N U hU (-P).
Proof.
move=> X U hU P.
have hExisting := @rectifiable_zero_negative_point R h2.
split; first exact: hExisting.1.
split; first exact: hExisting.2.1.
move=> hApprox.
have [phi hPhi] := @dirac_current_unit_test R h2 0%N U hU 0 Logic.I.
pose ev := @current_test_value R h2 0%N U hU 0%N.
pose action := @current_value R h2 0%N U hU 0%N.
have hCoefficient x : zero_form_value (ev phi x)= 1.
  rewrite (zero_coordinate_vector x).
  by rewrite dirac_current_evaluation in hPhi.
have hUnit : (@CurrentGlobalComass.value R h2 0%N 0%N U (ev phi)<=1)%E.
  apply: (@current_global_comass_bound R h2 0%N 0%N U (ev phi) 1).2=> x _.
  rewrite (@current_zero_form_coefficient_norm R h2 0%N (ev phi x)).
  change (is_true (`|zero_form_value (ev phi x)|<=1)).
  by rewrite hCoefficient normr1.
have hHalf : (0<(1/2:R)) by rewrite divr_gt0 // ltr0n.
have [Z [hZ [A [hA [f [hImage [hLip [hFlat hError]]]]]]]] := hApprox (1/2) hHalf.
pose Q := @CurrentFlatLipschitzPushforward.value R h2 0%N 0%N 0%N
  Z U hZ hU f hImage (metric_lipschitz_is_local hLip)
  (@open_euclidean_characteristic_current R h2 0%N Z hZ (smooth_compact_carrier A) hA) hFlat.
have hChart : @is_unsigned_current_chart R h2 0%N 0%N U hU Q.
  by exists Z,hZ,A,hA,f,hImage,hLip,hFlat.
have hPositive : 0<=action Q phi.
  apply: (@unsigned_zero_chart_positive_action R h2 0%N U hU Q phi hChart)=> x _.
  by rewrite hCoefficient.
have hBound := @current_mass_unit_absolute R h2 0%N 0%N U hU ((-P)-Q) phi hUnit.
have hSmall := le_lt_trans hBound hError.
rewrite lte_fin in hSmall.
pose E := @current_point_evaluation R h2 0%N 0%N U hU phi.
have hNegative : E (-P)= -1 := eq_trans
  (@current_value_negate R h2 0%N 0%N U hU P phi) (congr1 (fun t : R => -t) hPhi).
have hAction : E ((-P)-Q)= -1-E Q :=
  eq_trans (linB (hom_linear E) (-P) Q) (congr1 (fun t : R => t-E Q) hNegative).
change (is_true (`|E ((-P)-Q)|<(1/2:R))) in hSmall.
have hNonnegative : 0<=1+E Q := addr_ge0 ler01 hPositive.
have hOpposite : (-1-E Q)= -(1+E Q) by rewrite opprD.
rewrite hAction hOpposite normrN (ger0_norm hNonnegative) in hSmall.
have hAtLeast : 1<=1+E Q by rewrite lerDl.
have hContradiction := le_lt_trans hAtLeast hSmall.
have hHalfSmall : (1/2:R)<1 by lra.
have hImpossible := lt_trans hContradiction hHalfSmall.
by rewrite ltxx in hImpossible.
Qed.
