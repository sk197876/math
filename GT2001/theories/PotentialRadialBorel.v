(** Gilbarg and Trudinger (2001), Lemma 7.14, p. 161.
    The ray integrand and the translated signed potential kernel
    are Borel for a class-one field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  InnerMetric EuclideanDistributionMeasureContext HilbertFormCompactness
  RealNormUP NormMetric LocalUniquenessExample NormClassOneUP Hom
  NormMetricContinuity NormMetricJointScale NormMetricScaleContinuity NormClosureLaws
  RealMetricBackground TopologicalProductMaps BorelFunctionUP BorelFunctionBasic BorelFiniteRealProduct
  RealReciprocalBorel RealPower RealPowerContinuity RealPowerNaturalHausdorff.
From GT2001 Require Import PotentialDifferentialBorel.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialBorel.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation XT := (real_norm_metric_space GX).
Local Notation T := (inner_metric_space hX).
Local Notation M := (real_line_metric R).
Variable u : X -> R^o.
Variable D : X -> Hom X R^o.
Hypothesis hD : is_norm_class_one_field NX NS setT u D.
Variable x : X.

Local Lemma gt_7_14_translation_continuous : continuous (fun z : T => (x+z : T)).
Proof.
move=> z.
exact (continuous_comp (@euclidean_distribution_inner_to_norm R n z)
  (continuous_comp (@real_norm_metric_translate_continuous R X NX GX x z) (@euclidean_distribution_norm_to_inner R n (x+z)))).
Qed.

Local Lemma gt_7_14_negation_continuous : continuous (fun z : T => (-z : T)).
Proof.
have hg z : {for z, continuous (fun y : XT => (((-1:R)*:y) : XT))} :=
  @real_norm_metric_scale_continuous R X NX GX (-1) z.
move=> z.
have hNeg : {for z, continuous (fun y : XT => (-y : XT))}.
  have e : (fun y : XT => (((-1:R)*:y) : XT)) = fun y : XT => (-y : XT).
    by apply: funext=> y; rewrite scaleN1r.
  by move: (hg z); rewrite e.
exact: (continuous_comp (@euclidean_distribution_inner_to_norm R n z) (continuous_comp hNeg (@euclidean_distribution_norm_to_inner R n (-z)))).
Qed.

Theorem gt_7_14_ray_borel :
  is_borel_function (fun p : M*T => (D (x+p.1*:p.2) (-p.2) : M)).
Proof.
refine (@borel_function_composition [the topologicalType of (M*T)%type] [the topologicalType of (T*T)%type] M
  (fun p : M*T => ((x+p.1*:p.2 : T),(-p.2 : T))) (fun p : T*T => (D p.1 p.2 : M))
  _ (@gt_7_14_differential_evaluation_borel R n u D hD)).
apply: continuous_borel_function.
have hPair : continuous (fun p : M*T => (p.1,(p.2 : XT))).
  apply: topological_pair_continuous=> z.
  - exact: first_projection_continuous.
  exact: (continuous_comp (@second_projection_continuous M T z) (@euclidean_distribution_inner_to_norm R n z.2)).
have hScale : continuous (fun p : M*T => (p.1*:p.2 : T)).
  move=> z.
  exact: (continuous_comp (@hPair z) (continuous_comp
    (@real_norm_metric_joint_scale_continuous R X NX GX (z.1,(z.2 : XT)))
    (@euclidean_distribution_norm_to_inner R n (z.1*:z.2)))).
apply: topological_pair_continuous=> z.
- exact: (continuous_comp (@hScale z) (@gt_7_14_translation_continuous (z.1*:z.2))).
exact: (continuous_comp (@second_projection_continuous M T z) (@gt_7_14_negation_continuous z.2)).
Qed.

Theorem gt_7_14_signed_kernel_borel : (0 < n)%N ->
  is_borel_function (fun z : T => ((D (x+z) (-z)/(NX z)^+n) : M)).
Proof.
move=> hn.
apply: borel_finite_real_product.
- apply: (@borel_function_composition [the topologicalType of T] [the topologicalType of (T*T)%type] M
    (fun z : T => ((x+z : T),(-z : T))) (fun p : T*T => (D p.1 p.2 : M)));
    last exact: (@gt_7_14_differential_evaluation_borel R n u D hD).
  apply: continuous_borel_function.
  exact: topological_pair_continuous gt_7_14_translation_continuous gt_7_14_negation_continuous.
apply: (@borel_function_composition [the topologicalType of T] M M
  (fun z : T => ((NX z)^+n : M)) (fun w : M => (w^-1 : M)));
  last exact: real_reciprocal_borel.
apply: continuous_borel_function.
have hN : continuous (fun z : T => (NX z : M)).
  move=> z; exact: (continuous_comp (@euclidean_distribution_inner_to_norm R n z) (@real_norm_metric_norm_continuous R X NX GX z)).
have hPow := @real_power_continuous_comp R [the topologicalType of T]
  NX n%:R hN (inner_norm_nonnegative hX) ltac:(by rewrite ltr0n).
have e : (fun z : T => (real_power (NX z) n%:R : M)) = (fun z : T => ((NX z)^+n : M)).
  by apply: funext=> z; rewrite real_power_natural_exponent ?inner_norm_nonnegative.
by rewrite e in hPow.
Qed.
End RadialBorel.
