(** Federer (1969), 5.2.3, p. 535: the translated kernel is
    continuous jointly in the centre and point variables. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormClassOneUP
  NormClassZeroTopology NormRegularity GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness EuclideanDistributionMeasureContext
  RealMetricBackground ScalarNormExtendedEmbedding
  NormMetricSubtractContinuity TopologicalProductMaps
  EllipticKernelMass EllipticKernelSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_kernel_joint_continuous]: the
    two variables of the kernel in the double integral of
    Federer 5.2.3, p. 535, enter through their difference. *)
Theorem elliptic_kernel_joint_continuous (R : realType) m
    (psi : R_n R m -> R^o) eps :
  let hX := @euclidean_inner_productP R m in
  let GX := inner_norm_real_norm hX in
  let T := inner_metric_space hX in
  norm_class_all_orders GX (@scalar_absolute_value_norm R) setT psi ->
  continuous (fun p : T * T => (elliptic_kernel_cutoff psi eps (p.2-p.1) : real_line_metric R)).
Proof.
move=> hX GX T hPsi.
pose X := R_n R m.
pose NT := real_norm_metric_space GX.
pose phi (x : X) := elliptic_kernel_cutoff psi eps x.
pose NR (r : R^o) := `|r|.
pose GR := @scalar_absolute_value_norm R.
pose SR := real_norm_metric_space GR.
pose NX := inner_norm hX.
have h0 := @elliptic_kernel_translate_smooth R m psi 0 eps hPsi 0%N.
have hF : norm_class_zero NX NR setT phi.
  have hEq : (fun x : X => elliptic_kernel_cutoff psi eps (x-0)) = phi.
    by apply: funext=> x; rewrite subr0.
  rewrite hEq in h0.
  exact: norm_class_continuous h0.
have hF0 : continuous (fun x : NT => (phi x : SR)).
  move=> x; exact: (@norm_class_zero_continuous_at R X R^o NX NR GX GR setT phi x hF Logic.I).
have hFT : continuous (fun x : NT => (phi x : real_line_metric R)).
  move=> x; exact: continuous_comp (hF0 x) (@scalar_norm_real_identity_continuous R (phi x)).
have hPair : continuous (fun p : T*T => ((p.2 : NT),(p.1 : NT))).
  apply: topological_pair_continuous=> p.
  - exact: continuous_comp (@second_projection_continuous T T p)
      (@euclidean_distribution_inner_to_norm R m p.2).
  - exact: continuous_comp (@first_projection_continuous T T p)
      (@euclidean_distribution_inner_to_norm R m p.1).
have hDiff : continuous (fun p : T*T => (p.2-p.1 : NT)).
  move=> p.
  exact: continuous_comp (hPair p) (@real_norm_metric_subtract_continuous R X NX GX (p.2,p.1)).
move=> p; exact: continuous_comp (hDiff p) (hFT (p.2-p.1)).
Qed.
