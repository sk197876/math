(** Zero-degree extension checks for Federer (1969),
    4.1.28, pp. 384–385. The actual
    doubled positive Dirac on R^0 has
    mass two and compact support. Its
    fixed original unit test is retained
    for the normalized/simple-density comparison. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ZeroDimensionalCoefficients AlternatingForms AlternatingZero
  CurrentSpaces CurrentDirac CurrentDiracDensity DiracCurrentBounds CurrentPointEvaluation
  CurrentZeroCovectorMaps CurrentMassSealed CurrentMassFiniteAlgebra
  CurrentFiniteMassLinearBound CurrentGlobalComassSealed CurrentGlobalComassBound
  CurrentSupportGeometry SmoothCompactSet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section ZeroAmbientCurrentData.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation X := (R_n R 0%N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R 0%N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R 0%N)).
Local Notation U := (fun _ : X => True).
Local Notation hU := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C := (@current_space R h2 0%N U hU 0%N).
Local Notation DT := (@current_test_space R h2 0%N U hU 0%N).
Local Notation ev := (@current_test_value R h2 0%N U hU 0%N).
Local Notation action := (@current_value R h2 0%N U hU 0%N).
Local Notation P := (@dirac_current R h2 0%N U hU 0).
Local Notation M := (@CurrentMass.value R h2 0%N 0%N U hU).

(** Source for [zero_ambient_current_unit_test]:
    one actual original scalar test is
    the unit at every point of
    R^0 and has global comass at
    most one. No constant test outside
    the original compact test space is used.
    Degree-zero comparison with Federer 4.1.28, pp. 384–385. *)
Lemma zero_ambient_current_unit_test :
  exists phi : DT, (forall x, ev phi x=@zero_form R X R^o 1) /\
    (@CurrentGlobalComass.value R h2 0%N 0%N U (ev phi)<=1)%E.
Proof.
have [phi hPhi] := @dirac_current_unit_test R h2 0%N U hU 0 Logic.I.
have hCoefficient x : zero_form_value (ev phi x)= 1.
  rewrite (zero_coordinate_vector x).
  by rewrite dirac_current_evaluation in hPhi.
have hForm x : ev phi x=@zero_form R X R^o 1.
  rewrite -(zero_form_valueK (ev phi x)) hCoefficient; reflexivity.
exists phi; split; first exact: hForm.
apply: (@current_global_comass_bound R h2 0%N 0%N U (ev phi) 1).2=> x _.
rewrite current_zero_form_coefficient_norm.
change (is_true (`|zero_form_value (ev phi x)|<=1)).
by rewrite hCoefficient normr1.
Qed.

(** Source for [zero_ambient_current_compact]:
    every actual current on R^0 is
    compactly supported in its sole point,
    supporting both actual point-current boundary tests.
    Degree-zero comparison with Federer 4.1.28, pp. 384–385. *)
Lemma zero_ambient_current_compact (T : C) :
  @compact (real_norm_metric_space hNX) (@current_support R h2 0%N U hU 0%N T).
Proof.
pose K := @Build_smooth_compact_set R X NX hNX U [set 0] (fun _ _ => Logic.I)
  (@compact_set1 (real_norm_metric_space hNX) 0).
apply: (@current_support_compact_bound R h2 0%N 0%N U hU K T)=> x _.
exact: zero_coordinate_vector.
Qed.

(** Source for [double_zero_point_exact_mass]:
    the actual current twice the unit
    Dirac has original mass exactly two,
    by its original unit test and
    the sharp linear mass bound.
    Degree-zero comparison with Federer 4.1.28, pp. 384–385. *)
Lemma double_zero_point_exact_mass : M (2*:P)=(2:R)%:E.
Proof.
have hTwo : 0 <= (2 : R) by rewrite ler0n.
have hUpper := @current_finite_mass_scale_bound R h2 0%N 0%N U hU 2 P 1
  (@dirac_current_finite_mass R h2 0%N U hU 0 Logic.I).1.
rewrite (ger0_norm hTwo) mulr1 in hUpper.
have [phi [hForm hUnit]] := zero_ambient_current_unit_test.
pose E := @current_point_evaluation R h2 0%N 0%N U hU phi.
have hValue : E (2*:P)= 2.
  change (action (2*:P) phi = 2).
  rewrite linearZ hom_scaleE dirac_current_evaluation (hForm 0) zero_formK.
  change ((2 : R) * 1 = 2); exact: mulr1.
have hLower := @current_mass_unit_absolute R h2 0%N 0%N U hU (2*:P) phi hUnit.
change (is_true (`|E (2*:P)|%:E<=M (2*:P))%E) in hLower.
rewrite hValue (ger0_norm hTwo) in hLower.
apply/eqP; by rewrite eq_le hUpper hLower.
Qed.
End ZeroAmbientCurrentData.
