(** Federer (1969), 5.2.8(1), p. 544: the H^(m-1) integrals
    over the spheres of radius r are transformed by the dilation
    mu_r into integrals over the unit sphere. The Hausdorff degree
    k is arbitrary; Federer's case is k = m-1. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  HausdorffMeasure MeasureUP MeasureIntegralUP MeasureSubsetIntegral PartialFunctionUP
  PartialFunctionBasic PartialFunctionPrecomposition PartialZeroExtension SummableRealFunctionUP
  SummableRealArithmetic MeasureIntegralGraphEquivalence RestrictedIntegralIdentity
  SphereDilationMeasure SphereDilationIntegral EuclideanSphereMeasurable ExtendedRealOrderTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section KernelSphereSubset.
Variable R : realType.
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.

(** Source for [kernel_sphere_subset_cut_iff]: Federer 2.4.10,
    p. 85, as used for the sphere integrals of 5.2.8(1), p. 544.
    The integral of a total real function over A is the integral
    of the total function which vanishes off A. *)
Lemma kernel_sphere_subset_cut_iff (A : set X) (F : X -> R) a :
  is_measure_subset_integral mu A (real_total_integrand F) a <->
  is_measure_integral mu
    (real_total_integrand (fun w => if pselect (A w) then F w else 0)) a.
Proof.
have hGraph w z :
    partial_function_graph (partial_function_zero_extension
      (0 : extended_real_line R) A (real_total_integrand F)) w z <->
    partial_function_graph
      (real_total_integrand (fun w => if pselect (A w) then F w else 0)) w z.
  rewrite real_total_integrand_graph.
  case: (pselect (A w))=> hw.
  - by rewrite partial_function_zero_extension_on // real_total_integrand_graph.
  - by rewrite partial_function_zero_extension_off.
split=> hI.
- exact: (measure_integral_graph_equivalent hGraph hI).
- apply: (measure_integral_graph_equivalent _ hI)=> w z.
  by split=> h; apply/hGraph.
Qed.

(** Source for [kernel_sphere_subset_scale]: Federer 2.4.10,
    p. 85, and the linearity of the integral in 2.4.4, p. 82,
    applied to the sphere integrals of 5.2.8(1), p. 544. *)
Lemma kernel_sphere_subset_scale (A : set X) (F : X -> R) (b c : R) :
  is_measure_subset_integral mu A (real_total_integrand F) b%:E ->
  is_measure_subset_integral mu A
    (real_total_integrand (fun w => c * F w)) (c * b)%:E.
Proof.
move=> /kernel_sphere_subset_cut_iff hI.
apply/kernel_sphere_subset_cut_iff.
have hS := @real_total_integral_scale R X mu hm _ b c hI.
apply: (measure_integral_graph_equivalent _ hS)=> w z.
rewrite !real_total_integrand_graph.
by case: (pselect (A w))=> hw; rewrite ?mulr0.
Qed.
End KernelSphereSubset.

Section KernelSphereDilation.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) k).
Local Notation hH := (@hausdorff_measure_is_measure R (inner_metric_space ip) k).
Local Notation S := (fun r : R => [set w : X | N w = r]).

(** Source for [kernel_sphere_subset_restricted_iff]: Federer
    2.4.10, p. 85, with the restriction of 2.1.2, p. 54. The
    integral over the sphere of radius r is the integral for the
    restricted measure H^k on that sphere. *)
Lemma kernel_sphere_subset_restricted_iff (r : R)
    (f : partial_function X (extended_real_line R)) a :
  is_measure_subset_integral H (S r) f a <->
  is_measure_integral (spherical_hausdorff_measure m k r) f a.
Proof.
have hS := @euclidean_norm_sphere_hausdorff_measurable R m k r.
exact: (iff_sym (@restricted_integral_zero_extension_iff R
  (inner_metric_space ip) H hH (S r) f a hS)).
Qed.

(** Source for [kernel_sphere_dilation_iff]: Federer 5.2.8(1),
    p. 544, the transformation of the H^(m-1) integrals by the
    dilation mu_r, based on 3.2.13, p. 250. The exact graph is
    preserved, including undefined and infinite values. *)
Theorem kernel_sphere_dilation_iff (F : X -> R) (r : R) a :
  0 < r ->
  (is_measure_subset_integral H (S r) (real_total_integrand F) a <->
   is_measure_subset_integral H (S 1)
     (real_total_integrand (fun u => F (r *: u))) (((r ^+ k)^-1)%:E * a)%E).
Proof.
move=> hr.
have hGraph u z :
    partial_function_graph (partial_function_precompose
      (fun x : X => r *: x) (real_total_integrand F)) u z <->
    partial_function_graph (real_total_integrand (fun u => F (r *: u))) u z.
  by rewrite real_total_integrand_graph.
rewrite kernel_sphere_subset_restricted_iff kernel_sphere_subset_restricted_iff.
rewrite (@sphere_dilation_integral_iff R m k r _ a hr).
split=> hI.
- exact: (measure_integral_graph_equivalent hGraph hI).
- apply: (measure_integral_graph_equivalent _ hI)=> u z.
  by split=> h; apply/hGraph.
Qed.

(** Source for [kernel_sphere_dilation_integral]: Federer
    5.2.8(1), p. 544. A finite unit-sphere integral of F o mu_r
    gives r^k times that value as the integral of F over the
    sphere of radius r. *)
Theorem kernel_sphere_dilation_integral (F : X -> R) (r b : R) :
  0 < r ->
  is_measure_subset_integral H (S 1)
    (real_total_integrand (fun u => F (r *: u))) b%:E ->
  is_measure_subset_integral H (S r) (real_total_integrand F) (r ^+ k * b)%:E.
Proof.
move=> hr hI.
apply/(kernel_sphere_dilation_iff F _ hr).
have hc : r ^+ k != 0 := lt0r_neq0 (exprn_gt0 k hr).
by rewrite -EFinM mulrA mulVf // mul1r.
Qed.

(** Source for [kernel_sphere_contraction_integral]: Federer
    5.2.8(1), p. 544, the converse transformation: a finite
    integral of F over the sphere of radius r gives r^(-k) times
    that value as the unit-sphere integral of F o mu_r. *)
Theorem kernel_sphere_contraction_integral (F : X -> R) (r a : R) :
  0 < r ->
  is_measure_subset_integral H (S r) (real_total_integrand F) a%:E ->
  is_measure_subset_integral H (S 1)
    (real_total_integrand (fun u => F (r *: u))) ((r ^+ k)^-1 * a)%:E.
Proof.
move=> hr hI.
have h := (kernel_sphere_dilation_iff F a%:E hr).1 hI.
by rewrite -EFinM in h.
Qed.
End KernelSphereDilation.
