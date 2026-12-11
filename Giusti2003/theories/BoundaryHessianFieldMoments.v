(** Giusti (2003), section 10.2, equations (10.38)–(10.39).
    Assemble the coordinate weak Hessian into homomorphism
    columns and identify its quadratic moment. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerNorm InnerMetric Hom ClassOneWeakHarmonic MeasureUP
  MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP
  EllipticFiniteTestIntegrals PartialFunctionBasic MeasurableFunctionUP TotalScalarLpUP
  TotalScalarLpFiniteSeminorm.
From Giusti2003 Require Import DirichletGradientAssembly DirichletEuclideanMeasurability BoundaryTangentialGradientMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHessianFieldMoments.
Variables (R : realType) (E : choiceType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation HT := (inner_metric_space hH).
Local Notation e := (@coordinate_basis R m).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M f := (@is_measure_measurable_function R E HT mu (partial_function_total (f : E -> HT))).
Local Notation L f := (total_scalar_lp mu (2:R)%:E f).
Local Notation N f := (finite_total_scalar_lp_norm mu (2:R)%:E f).
Local Notation G W x := (@giusti_10_61_assemble_gradient R m k (fun i j => W i j x)).

Theorem giusti_10_38_column_square_moment (W : 'I_m -> 'I_k -> E -> R) :
  (forall i j, L (W i j)) ->
  exists b, M (fun x => G W x) /\ I (fun x => (NH (G W x))^+2) b.
Proof.
move=> hW.
pose b := \sum_(i < m) \sum_(j < k) (N (W i j))^+2.
exists b; split.
- apply: (@giusti_10_61_euclidean_gradient_measurable R E m k mu hm _)=> -[i j].
  have e0 : (fun x => G W x (e i) j) = W i j.
    by apply: funext=> x; rewrite giusti_10_61_assembled_gradientE.
  by rewrite e0; exact: (hW i j).2.1.
have hI : I (fun x => \sum_(i < m) \sum_(j < k) (W i j x)^+2) b.
  apply: (@elliptic_finite_test_integrals_sum R E mu hm 'I_m)=> i.
  apply: (@elliptic_finite_test_integrals_sum R E mu hm 'I_k)=> j.
  exact: (@giusti_10_3_scalar_lp_quadratic_moment R E mu hm (W i j) (hW i j)).1.
apply: (measure_integral_graph_equivalent _ hI)=> x z.
rewrite !real_total_integrand_graph elliptic_hom_norm_square.
suff -> : (\sum_(i < m) \sum_(j < k) (G W x (e i) j)^+2) =
    \sum_(i < m) \sum_(j < k) (W i j x)^+2 by [].
by apply: eq_bigr=> i _; apply: eq_bigr=> j _; rewrite giusti_10_61_assembled_gradientE.
Qed.
End BoundaryHessianFieldMoments.
