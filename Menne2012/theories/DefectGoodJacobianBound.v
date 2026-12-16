(** Menne (2012), proof of 5.7(7), p. 30.
    Integrate the lower bound on the projection Jacobian
    on the good region. The null exceptional planes can
    be omitted before applying the density comparison. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  Hom EuclideanHomOperator EuclideanRectangularAdjoint AdjointUP ProjectionNorm
  MeasureUP MeasureBasic MeasureAlmostUP MeasureNullModification MeasureDensity
  NonnegativeDensitySetLowerBound RealFiniteDensityIntegral
  ContinuousRadonDensity SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds.
From Menne2012 Require Import DefectProjectionJacobian.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DefectGoodJacobianBound.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R n).
Local Notation F := (R_n R m).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable p : Hom E F.
Hypothesis projection_p : is_orthogonal_projection (@euclidean_inner_product R n)
  (@euclidean_inner_product R m) (hom_as_linear p).
Local Notation J := (menne_defect_bundle_jacobian p).
Variable V : set GB -> \bar R.
Local Notation mu := (varifold_weight V).
Local Notation nu := (menne_defect_jacobian_measure p V).

Theorem menne_defect_jacobian_good_lower (A : set X) (epsilon : R) :
  is_varifold V -> 0 <= epsilon -> 0 < 1 - m%:R * epsilon^+2 ->
  measure_almost_everywhere_on V (pi @^-1` A)
    [set z | euclidean_operator_norm ((set_val z.2 : Hom E E) -
        hom_comp (euclidean_rectangular_adjoint p) p) <= epsilon] ->
  forall B, B `<=` A -> (((1-m%:R*epsilon^+2)%:E) * mu B <= nu B)%E.
Proof.
move=> is_V nonnegative_e positive_c.
pose good := [set z : GB | euclidean_operator_norm ((set_val z.2 : Hom E E) -
  hom_comp (euclidean_rectangular_adjoint p) p) <= epsilon].
move=> good_ae B sub_B.
have measure_V := varifold_measure is_V.
pose rho := measure_with_density V (real_total_integrand J).
pose S := pi @^-1` B.
pose D := S `&` good.
have nonnegative_J z : 0 <= J z := (andP (menne_defect_bundle_jacobian_bounds projection_p z)).1.
have measure_rho := @measure_with_density_is_measure R GB V measure_V _
  (@continuous_radon_density_nonnegative R GB V measure_V J nonnegative_J).
have equal_mass : V D = V S.
  apply: (@measure_null_modification_value R GB V measure_V D S ((pi @^-1` A) `\` good) good_ae).
  move=> z outside; split; first by case.
  move=> hz; split=> //.
  apply: contrapT=> not_good; apply: outside; split=> //.
  exact: sub_B z.1 hz.
have nonnegative_extended z : (0 <= (J z)%:E)%E by rewrite lee_fin nonnegative_J.
have lower := @nonnegative_density_set_lower_bound R GB V rho measure_V
  (fun z => (J z)%:E) D (1-m%:R*epsilon^+2)
  (real_finite_density_total_laws (measure_with_density_laws V _))
  nonnegative_extended positive_c.
have c_lower z : D z -> (((1-m%:R*epsilon^+2)%:E) <= (J z)%:E)%E.
  move=> [_ hz]; rewrite lee_fin.
  exact: (@menne_defect_bundle_jacobian_lower R m n p projection_p z epsilon nonnegative_e hz).
change (((1-m%:R*epsilon^+2)%:E) * V S <= rho S)%E.
rewrite -equal_mass; exact: le_trans (lower c_lower) (measure_mono measure_rho (@subIsetl GB S good)).
Qed.

End DefectGoodJacobianBound.
