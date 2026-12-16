(** Grafakos (2014), Example 2.2.9, p. 109, and (2.2.15), p. 112.
    The finite product Gaussian has unit integral. Its dilations
    and translates retain that normalization. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology num_normedtype normed_module realfun ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric NormMetricContinuity
  EuclideanDistributionMeasureContext EuclideanLebesgueDimensions EuclideanFiniteProductIntegral
  EuclideanPositiveAffineIntegral GaussianProductIntegrand RealMetricBackground
  MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP SummableRealArithmetic
  RealExponentialUP RealExponentialSealed RealExponentialDifferential CircularTrigonometrySealed.
From Grafakos2014 Require Import GaussianNormalization GaussianContourContinuity.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianKernel.
Variable R : realType.
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation exp := (@RealExponential.exponential R).
Local Notation T m := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N m := (inner_norm (@euclidean_inner_productP R m)).
Local Notation Leb m := (@euclidean_lebesgue_measure R m).
Local Notation hLeb m := (@euclidean_lebesgue_is_measure R m).
Local Notation I m f a := (is_measure_integral (Leb m) (real_total_integrand f) a%:E).

Definition grafakos_gaussian n (x : T n) := exp (-pi*(N n x)^+2).
Local Notation G := grafakos_gaussian.

Lemma grafakos_gaussian_positive n (x : T n) : 0 < G x.
Proof. rewrite /grafakos_gaussian; exact: (real_exponential_positive (RealExponential.laws R) _). Qed.

Lemma grafakos_gaussian_even n (x : T n) : G (-x) = G x.
Proof. by rewrite /grafakos_gaussian inner_normN. Qed.

Lemma grafakos_gaussian_continuous n :
  continuous (@G n : T n -> real_line_metric R).
Proof.
have hExp := @grafakos_scalar_differential_continuous R exp
  (fun t => ex_intro _ _ (@real_exponential_differential R t)).
have hN : continuous (fun x : T n => (N n x : real_line_metric R)).
  move=> x.
  exact: (continuous_comp (@euclidean_distribution_inner_to_norm R n x)
    (@real_norm_metric_norm_continuous R _ (N n) (inner_norm_real_norm (@euclidean_inner_productP R n)) x)).
have hS : continuous (fun x : T n => ((N n x)^+2 : real_line_metric R)).
  move=> x; exact: (continuous_comp (@hN x) (@exprn_continuous R 2 (N n x))).
have hA : continuous (fun x : T n => (-pi*(N n x)^+2 : real_line_metric R)).
  move=> x; apply: (@continuousM R [the topologicalType of T n] (fun _ => -pi) _ x).
  - exact: cst_continuous.
  exact: hS.
move=> x; exact: (continuous_comp (@hA x) (@hExp _)).
Qed.

Theorem grafakos_gaussian_unit_integral n : I n (@G n) 1.
Proof.
have h := @euclidean_finite_product_integral R n
  (fun _ t => exp (-pi*t^+2)) (fun _ => 1) (fun _ => @grafakos_2_2_9_unit_gaussian_integral R).
rewrite prodr_const expr1n in h.
have e x : G (x : T n) = \prod_(j < n) exp (-pi*(x j)^+2).
  rewrite /grafakos_gaussian inner_norm_sqr /euclidean_inner_product mulr_sumr real_exponential_finite_sum.
  by apply: eq_bigr=> j _; rewrite expr2.
apply: (measure_integral_graph_equivalent _ h)=> x z.
by rewrite !real_total_integrand_graph e.
Qed.

Definition grafakos_gaussian_approximate_kernel n (r : R) (c x : T n) :=
  (r^+n)^-1*G (r^-1*:(x-c)).

Theorem grafakos_gaussian_approximate_kernel_integral n (r : R) (c : T n) :
  0 < r -> I n (grafakos_gaussian_approximate_kernel r c) 1.
Proof.
move=> hr.
have hi := @euclidean_positive_affine_integral R n c r _ 1 hr (@grafakos_gaussian_unit_integral n).
have h := @real_total_integral_scale R (T n) (Leb n) (hLeb n) _ _ ((r^+n)^-1) hi.
have hR : r^+n != 0 by rewrite gt_eqF ?exprn_gt0.
by rewrite mulr1 (mulVf hR) in h.
Qed.
End GaussianKernel.
