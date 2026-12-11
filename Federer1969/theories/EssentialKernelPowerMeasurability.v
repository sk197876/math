(** Federer (1969), 5.2.7, p. 542: the radial powers in the
    local majorants are measurable at every real exponent. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  InnerNormDifferential HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormDifferentialLocal NormDifferentialChain NormClassOneLaws
  RealPower RealPowerDifferential EssentialKernelHigherDilation EssentialKernelMeasurability
  EuclideanLebesgueDimensions PartialFunctionBasic MeasurableFunctionUP
  MeasurableGraphEquivalence TotalVectorNormIntegrability SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [essential_kernel_radial_power_measurable]: Federer
    5.2.7, p. 542. A real power of the Euclidean radius is measurable,
    since the two factors in the composition are differentiable off
    the origin. Negative exponents and the conventional value there
    cause no restriction on measurability. *)
Lemma essential_kernel_radial_power_measurable (R : realType) m (p : R) :
  is_measure_measurable_function (@euclidean_lebesgue_measure R m)
    (real_total_integrand (fun x:R_n R m=>real_power (inner_norm (@euclidean_inner_productP R m) x) p)).
Proof.
pose X:=R_n R m.
pose hInner:=@euclidean_inner_productP R m.
pose N:=inner_norm hInner.
pose hN:=inner_norm_real_norm hInner.
pose hR:=@scalar_absolute_value_norm R.
pose A:=fun x:X=>is_true (x!=0).
pose g:=fun x:X=>real_power (N x) p.
pose L:=fun x:X=>hom_comp (real_power_linear_term p (N x)) (inner_norm_gradient hInner x).
have hDiff x (hx : A x) : has_norm_differential N (fun y:R^o=>`|y|) A g x (L x).
  have hPos : 0 < N x by rewrite (@real_norm_positive R X N hN.1 hN.2).
  have hChain := norm_differential_chain hN hR hR
    (@inner_norm_differential R X (@euclidean_inner_product R m) hInner x hx)
    (@real_power_differential R p (N x) hPos).
  exact: (norm_differential_restrict (fun _ (_ : A _) => conj I I)
    (@essential_kernel_punctured_interior R X N hN x hx) hChain).
have hClass := @norm_everywhere_differentiable_class_zero R X R^o N (fun y:R^o=>`|y|)
  hR A g L hDiff.
have hg := @essential_kernel_measurable R m R^o (fun y:R^o=>`|y|) hR g hClass.
have hNorm := @total_vector_norm_integrand_measurable R X R^o (fun y:R^o=>`|y|) hR
  (@euclidean_lebesgue_measure R m) (euclidean_lebesgue_is_measure R m) g hg.
apply: (measurable_function_graph_equivalent _ hNorm)=>x y.
by rewrite !real_total_integrand_graph /g (ger0_norm (real_power_nonnegative _ _)).
Qed.
