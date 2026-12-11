(** Giusti (2003), section 10.2, (10.30)–(10.31).
    Assemble the actual weak second partials into columns.
    Interchanging the inner and outer differentiation indices
    preserves the total quadratic moment. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerNormInequalities Hom MeasureUP
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence SummableRealFunctionUP
  EllipticFiniteTestIntegrals ClassOneWeakHarmonic
  PartialFunctionBasic MeasurableFunctionUP TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From Giusti2003 Require Import DirichletGradientAssembly DirichletEuclideanMeasurability
  BoundaryTangentialGradientMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHessianColumnAssembly.
Variables (R : realType) (E : choiceType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation HT := (inner_metric_space hH).
Local Notation e := (@coordinate_basis R m).
Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation J := [the finType of ('I_m * 'I_k)%type].
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M f := (is_measure_measurable_function mu (partial_function_total (f : E -> HT))).
Local Notation L := (total_scalar_lp mu (2:R)%:E).
Local Notation square G x := (\sum_(i < m) (NH (G i x))^+2).
Local Notation Col W := (fun i x => build (fun l j => W i l j x)).
Local Notation coordSq W x := (\sum_(i < m) \sum_(l < m) \sum_(j < k) (W i l j x)^+2).

Lemma giusti_10_30_assembled_hessian_square (W : 'I_m -> 'I_m -> 'I_k -> E -> R) x :
  square (Col W) x = coordSq W x.
Proof.
apply: eq_bigr=> i _.
rewrite elliptic_hom_norm_square.
apply: eq_bigr=> l _.
by apply: eq_bigr=> j _; rewrite giusti_10_61_assembled_gradientE.
Qed.

Lemma giusti_10_30_hessian_square_transpose (W : 'I_m -> 'I_m -> 'I_k -> E -> R) x :
  square (Col (fun i l => W l i)) x = square (Col W) x.
Proof. by rewrite !giusti_10_30_assembled_hessian_square exchange_big. Qed.

Theorem giusti_10_38_assembled_hessian_moments (W : 'I_m -> 'I_m -> 'I_k -> E -> R) a :
  (forall i l j, L (W i l j)) -> I (fun x => coordSq W x) a ->
  exists b : 'I_m -> R,
    (forall i, M (Col W i) /\ I (fun x => (NH (Col W i x))^+2) (b i)) /\
    \sum_(i < m) b i = a.
Proof.
move=> hW ha.
pose b i := \sum_(q : J) (finite_total_scalar_lp_norm mu (2:R)%:E (W i q.1 q.2))^+2.
have hb i : I (fun x => (NH (Col W i x))^+2) (b i).
  have h := @elliptic_finite_test_integrals_sum R E mu hm J
    (fun q x => (W i q.1 q.2 x)^+2)
    (fun q => (finite_total_scalar_lp_norm mu (2:R)%:E (W i q.1 q.2))^+2)
    (fun q => (@giusti_10_3_scalar_lp_quadratic_moment R E mu hm _ (hW i q.1 q.2)).1).
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  rewrite !real_total_integrand_graph elliptic_hom_norm_square pair_bigA.
  suff -> : (\sum_(q : J) (Col W i x (e q.1) q.2)^+2) = \sum_(q : J) (W i q.1 q.2 x)^+2 by [].
  by apply: eq_bigr=> q _; rewrite giusti_10_61_assembled_gradientE.
exists b; split.
- move=> i; split; last exact: hb i.
  apply: (@giusti_10_61_euclidean_gradient_measurable R E m k mu hm (Col W i))=> [[l j]].
  have e0 : (fun x => Col W i x (e l) j) = W i l j.
    by apply: funext=> x; rewrite giusti_10_61_assembled_gradientE.
  by rewrite e0; exact: (hW i l j).2.1.
have h := @elliptic_finite_test_integrals_sum R E mu hm [the finType of 'I_m] _ b hb.
have e0 : (fun x => square (Col W) x) = fun x => coordSq W x.
  by apply: funext=> x; rewrite giusti_10_30_assembled_hessian_square.
rewrite e0 in h.
exact: EFin_inj (measure_integral_unique h ha).
Qed.
End BoundaryHessianColumnAssembly.
