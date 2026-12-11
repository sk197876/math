(** Zero-degree extension check for Federer (1969),
    4.1.28(4)–(5), p. 385. Literal
    simplicity forces the coefficient one at
    each zero-dimensional carrier point. The
    actual positive Dirac of multiplicity two
    therefore separates the normalized-orientation extension
    from the literal simple-density extension. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading ExteriorPowers SimpleZeroDegree
  AlternatingForms AlternatingZero AlternatingPairing CurrentDiracDensity CurrentDirac
  CurrentSpaces CurrentPointEvaluation CurrentMassSealed RectifiableCurrentCharacterisationUP
  IntegerTangentDensityMassData ZeroAmbientCurrentPointData DoubleZeroPointNormalised
  FiniteZeroHausdorffPointData HausdorffMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic
  PointMassMeasure PointMassIntegral PointMassPartialIntegral MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP PartialFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [double_zero_point_not_integer_zero_extension]:
    the actual doubled unit Dirac cannot
    have a literal simple zero-vector density
    relative to H^0 restricted to a
    subset of its support. The contradiction
    uses its fixed actual unit test;
    no approximate or representability assumption is added.
    Degree-zero comparison with Federer 4.1.28(4)–(5), p. 385. *)
Theorem double_zero_point_not_integer_zero_extension (R : realType) (h2 : (1+1:R)!=0) :
  let X := R_n R 0%N in
  let U := fun _ : X => True in
  let hU := fun (x : X) (_ : True) => norm_full_domain_interior
    (inner_norm (@euclidean_inner_productP R 0%N)) x in
  let P := @dirac_current R h2 0%N U hU 0 in
  ~@is_integer_tangent_density_current R h2 0%N 0%N U hU ((2:R)*:P).
Proof.
move=> X U hU P hFour.
pose T := (2:R)*:P.
pose H := @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R 0%N)) 0%N.
have [B [f [_ [_ [_ [hOff [_ [_ [_ [hAction hGeometry]]]]]]]]]] :=
  @integer_tangent_density_mass_data R h2 0%N 0%N U hU T hFour.
have [phi [hForm _]] := @zero_ambient_current_unit_test R h2.
pose ev := @current_test_value R h2 0%N U hU 0%N.
pose E := @current_point_evaluation R h2 0%N 0%N U hU phi.
have hValue : E T= 2.
  change (@current_value R h2 0%N U hU 0%N ((2:R)*:P) phi = 2).
  by rewrite current_value_scale /P dirac_current_evaluation (hForm 0) zero_formK mulr1.
have hI := hAction phi.
rewrite (@zero_dimensional_hausdorff_point_mass R) in hI.
have hPoint := @point_mass_real_integral R X 0 (fun x => pairing (f x) (ev phi x)).
have hEquation := EFin_inj (measure_integral_unique hI hPoint).
change (E T=pairing (f 0) (ev phi 0)) in hEquation.
have hEval : ev phi 0=@zero_form R X R^o 1 := hForm 0.
rewrite hValue hEval in hEquation.
case: (pselect (B 0))=> hB.
- have hAt := (measure_almost_everywhere_on_implication H B _).1 hGeometry.
  rewrite /H (@zero_dimensional_hausdorff_point_mass R) in hAt.
  have [q [hSimple _]] := (@point_mass_almost_iff R X 0 _).1 hAt hB.
  have hUnit := (simple_zero_iff (f 0)).1 hSimple.
  change (f 0=@current_scalar_multivector_unit R 0%N) in hUnit.
  rewrite hUnit current_scalar_multivector_unit_pairing zero_formK in hEquation.
  by lra.
- rewrite (@hOff 0 hB) (bil0l (@pairing_bilinear R X R^o 0%N)) in hEquation.
  by lra.
Qed.
