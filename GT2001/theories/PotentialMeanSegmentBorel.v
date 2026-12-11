(** Gilbarg and Trudinger (2001), Lemma 7.16, pp. 162–163,
    (7.41). The signed segment derivative and its majorant are
    Borel functions of the endpoint and the time. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology num_normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  InnerMetric HilbertFormCompactness RealNormUP NormClassOneUP Hom NormMetric NormMetricContinuity NormMetricJointScale
  EuclideanDistributionMeasureContext EuclideanAdditiveGroup RealMetricBackground
  BorelFunctionUP BorelFunctionBasic TopologicalBorel TopologicalProductMaps
  BorelFiniteRealProduct.
From GT2001 Require Import PotentialDifferentialBorel.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanSegmentBorel.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation M := (real_line_metric R).
Local Notation MT := [the topologicalType of (M*T)%type].
Local Notation NS := (fun z : R^o => `|z|).
Variable x : T.
Local Notation F p := (x+p.1*:(p.2-x)).

Local Lemma gt_7_16_segment_translation_continuous (w : T) :
  continuous (fun z : T => (w+z : T)).
Proof. exact: (@euclidean_translation_continuous R n w). Qed.

Local Lemma gt_7_16_segment_offset_continuous :
  continuous (fun p : M*T => (p.2-x : T)).
Proof.
have e : (fun p : M*T => (p.2-x : T)) = fun p : M*T => ((-x)+p.2 : T).
  by apply: funext=> p; rewrite addrC.
rewrite e=> p.
exact: (continuous_comp (@second_projection_continuous M T p)
  (@gt_7_16_segment_translation_continuous (-x) p.2)).
Qed.

Local Lemma gt_7_16_segment_evaluation_continuous :
  continuous (fun p : M*T => (F p : T)).
Proof.
have hPair : continuous (fun p : M*T => (p.1,(p.2-x : XT))).
  apply: topological_pair_continuous=> z.
  - exact: first_projection_continuous.
  exact: (continuous_comp (@gt_7_16_segment_offset_continuous z)
    (@euclidean_distribution_inner_to_norm R n (z.2-x))).
move=> z.
exact: (continuous_comp (@hPair z) (continuous_comp
  (@real_norm_metric_joint_scale_continuous R _ NX GX (z.1,(z.2-x : XT)))
  (continuous_comp (@euclidean_distribution_norm_to_inner R n (z.1*:(z.2-x)))
    (@gt_7_16_segment_translation_continuous x (z.1*:(z.2-x)))))).
Qed.

Theorem gt_7_16_mean_segment_borel (u : T -> R^o) (D : T -> Hom T R^o) :
  is_norm_class_one_field NX NS setT u D ->
  is_borel_function (fun p : M*T => (D (F p) (p.2-x) : M)).
Proof.
move=> hD.
apply: (@borel_function_composition MT [the topologicalType of (T*T)%type] M
  (fun p : M*T => ((F p : T),(p.2-x : T))) (fun p : T*T => (D p.1 p.2 : M)));
  last exact: (@gt_7_14_differential_evaluation_borel R n u D hD).
apply: continuous_borel_function.
exact: topological_pair_continuous gt_7_16_segment_evaluation_continuous
  gt_7_16_segment_offset_continuous.
Qed.

Theorem gt_7_16_mean_segment_majorant_borel (f : T -> M) :
  is_borel_function f ->
  is_borel_function (fun p : M*T => (f (F p)*NX (p.2-x) : M)).
Proof.
move=> hF.
apply: borel_finite_real_product.
- exact: (@borel_function_composition MT T M _ f
    (continuous_borel_function gt_7_16_segment_evaluation_continuous) hF).
apply: continuous_borel_function=> p.
exact: (continuous_comp (@gt_7_16_segment_offset_continuous p)
  (continuous_comp (@euclidean_distribution_inner_to_norm R n (p.2-x))
    (@real_norm_metric_norm_continuous R _ NX GX (p.2-x)))).
Qed.
End MeanSegmentBorel.
