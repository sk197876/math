(** Federer (1969), 5.2.8(5), p. 543, first conclusion: if K is of
    class infinity on R^m - {0} and positively homogeneous of degree
    1-m, then int_{S^(m-1)} D_i K dH^(m-1) = 0 for i = 1, ..., m. The
    vector integral is taken of the total function which equals D_i K
    on the unit sphere and vanishes off it. It exists for a separable
    complete coefficient space, and every continuous linear functional
    annihilates it by KernelDerivativeMeanZeroFunctional. The
    Euclidean statement uses Hom(R^q, R^q) with the operator norm. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  FiniteNormMetricPolish HomSpaceTopology HomSpaceNormTopology
  NormClassOneUP NormRegularity NormPartialDerivative CompleteMetricUP
  HausdorffMeasure MeasureUP MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP MeasurableTotalCutoff
  SummableRealFunctionUP RealSubsetIntegralGraph EuclideanSphereMeasurable
  ContinuousRealFunctional MeasureVectorIntegralUP VectorDaniellHypotheses
  TotalVectorIntegralDomination WeakDerivativeFieldVectorIntegral
  EssentialHomogeneityUP EssentialKernelSphereProfileIntegral
  KernelSphereDilation KernelSphereVectorIntegral
  KernelDerivativeMeanZeroHomogeneity KernelDerivativeMeanZeroFunctional.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section KernelDerivativeMeanZero.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) (m-1)).
Local Notation hH := (@hausdorff_measure_is_measure R (inner_metric_space ip) (m-1)).
Local Notation S := ([set u : X | N u = 1]).
Local Notation punctured := (fun w : X => is_true (w != 0)).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Local Notation Vm := (real_norm_metric_space hNV).

(** Source for [kernel_derivative_sphere_mean_zero]: Federer
    5.2.8(5), p. 543, first conclusion, int_{S^(m-1)} D_i K dH^(m-1) = 0,
    with the vector integral of 2.4.12, p. 87. The integrand is D_i K
    on the unit sphere and 0 off it. Its existence follows from the
    bound ||D_i K|| on the sphere, whose integral is finite since D_i K
    is continuous off the origin. Its value is 0 because every
    continuous linear functional annihilates it. *)
Theorem kernel_derivative_sphere_mean_zero (i : 'I_m) (K Ki : X -> V) :
  (0 < m)%N ->
  norm_class_all_orders hN hNV punctured K ->
  (forall w, w != 0 -> has_norm_partial_derivative NV K w i (Ki w)) ->
  kernel_positively_homogeneous (1 - m%:R) K ->
  is_separable_normed_space hNV -> is_complete_metric_space Vm ->
  is_measure_vector_integral H (partial_function_total (fun u : X =>
    ((if pselect (S u) then Ki u else 0) : Vm))) 0.
Proof.
move=> hDim hK hKi hHom hSep hComplete.
have hKiC : norm_class_zero N NV punctured Ki :=
  kernel_partial_derivative_smooth_class_zero hK hKi.
have hSP : S `<=` punctured.
  move=> u hu; rewrite -(@real_norm_positive R X N hN.1 hN.2).
  by rewrite (_ : N u = 1) ?ltr01.
have [q hq] := kernel_sphere_profile_integral hNV hDim hSP hKiC.
have hG := proj1 (kernel_sphere_subset_cut_iff H S _ _) hq.
have hMeasKi := @kernel_sphere_punctured_measurable R m (m-1) V NV hNV Ki hKiC.
have hS1 := @euclidean_norm_sphere_hausdorff_measurable R m (m-1) 1.
have hCut := @measurable_total_cutoff R _ Vm H hH S
  (fun u : X => (Ki u : Vm)) 0 hS1 hMeasKi.
have hBound (u : X) :
    NV (if pselect (S u) then Ki u else 0) <= (if pselect (S u) then NV (Ki u) else 0).
  case: (pselect (S u))=> hu; first exact: lexx.
  by rewrite (real_seminorm_zero hNV.1).
have [z [hz _]] := @dominated_total_vector_integral_exists R _ V NV hNV hComplete
  H hH _ _ q hSep hCut hG hBound.
suff hz0 : z = 0 by rewrite hz0 in hz.
apply: (@continuous_real_functionals_separate R V NV hNV)=> a ha.
rewrite linear0.
have hI := hz.2 a ha.
have hIa : is_measure_integral H
    (real_total_integrand (fun u => a (if pselect (S u) then Ki u else 0))) (a z)%:E.
  apply: (measure_integral_graph_equivalent _ hI)=> u t.
  by rewrite total_functional_evaluation_graph real_total_integrand_graph.
have hZero := kernel_derivative_functional_mean_zero hDim hK hKi hHom ha.
have hOn u : S u -> a (if pselect (S u) then Ki u else 0) = a (Ki u).
  by move=> hu; case: (pselect (S u)).
have hOff u : ~ S u -> a (if pselect (S u) then Ki u else 0) = 0.
  move=> hu; case: (pselect (S u))=> [hS|hS]; first by [].
  exact: linear0.
have hZ := proj1 (@real_subset_integral_total R _ H S (fun u => a (Ki u))
  (fun u => a (if pselect (S u) then Ki u else 0)) _ hOn hOff) hZero.
by have [] := measure_integral_unique hIa hZ.
Qed.
End KernelDerivativeMeanZero.

Section KernelDerivativeMeanZeroOperator.
Variable R : realType.
Variables m q : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R q).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation H := (@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R m)) (m-1)).
Local Notation S := ([set u : X | N u = 1]).
Local Notation Z := (Hom Y Y).
Local Notation NZ := (hom_operator_norm (@euclidean_inner_productP R q)
  (@euclidean_inner_productP R q) (@coordinate_basisP R q)).
Local Notation hNZ := (hom_operator_norm_real_norm (@euclidean_inner_productP R q)
  (@euclidean_inner_productP R q) (@coordinate_basisP R q)).
Local Notation Zm := (real_norm_metric_space hNZ).

(** Source for [federer_5_2_8_sphere_mean_zero]: Federer 5.2.8(5),
    p. 543, first conclusion, in the setting of 5.2.8, p. 542:
    K : R^m - {0} -> Hom(R^q, R^q) of class infinity with
    K(t x) = t^(1-m) K(x) for t > 0. Then int_{S^(m-1)} D_i K dH^(m-1) = 0,
    where Hom(R^q, R^q) carries the operator norm. *)
Theorem federer_5_2_8_sphere_mean_zero (i : 'I_m) (K Ki : X -> Z) :
  (0 < m)%N ->
  norm_class_all_orders hN hNZ (fun w : X => is_true (w != 0)) K ->
  (forall w, w != 0 -> has_norm_partial_derivative NZ K w i (Ki w)) ->
  kernel_positively_homogeneous (1 - m%:R) K ->
  is_measure_vector_integral H (partial_function_total (fun u : X =>
    ((if pselect (S u) then Ki u else 0) : Zm))) 0.
Proof.
move=> hDim hK hKi hHom.
have [k [basis hBasis]] :=
  hom_space_finite_basis (@coordinate_basisP R q) (@coordinate_basisP R q).
have hSep := @finite_norm_metric_separable R Z NZ hNZ k basis hBasis.
have hComplete := @finite_norm_metric_complete R Z NZ hNZ k basis hBasis.
exact: (kernel_derivative_sphere_mean_zero hDim hK hKi hHom hSep hComplete).
Qed.
End KernelDerivativeMeanZeroOperator.
