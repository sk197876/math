(** Gilbarg and Trudinger (2001), Lemma 7.12, pp. 159–160, (7.34).
    The order-one kernel and its positive powers in the weighted
    Hölder argument are Borel on the original domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  InnerMetric HilbertFormCompactness RealNormUP NormMetric EuclideanDistributionMeasureContext
  RealMetricBackground NormMetricContinuity NormMetricSubtractContinuity TopologicalProductMaps
  RealPower BorelFunctionUP BorelFunctionBasic.
From GT2001 Require Import PotentialPowerBorel.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OrderOneKernel.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation M := (real_line_metric R).
Local Notation TT := [the topologicalType of (T*T)%type].
Local Notation K := (fun z : T*T => (real_power (NX (z.1-z.2)) (1-n%:R) : M)).

Theorem gt_7_12_order_one_kernel_borel :
  is_borel_function K.
Proof.
have hPair : continuous (fun p : T*T => ((p.1 : XT),(p.2 : XT))).
  apply: topological_pair_continuous=> z.
  - exact: (continuous_comp (@first_projection_continuous T T z)
      (@euclidean_distribution_inner_to_norm R n z.1)).
  exact: (continuous_comp (@second_projection_continuous T T z)
    (@euclidean_distribution_inner_to_norm R n z.2)).
have hN : continuous (fun p : T*T => (NX (p.1-p.2) : M)).
  move=> z.
  exact: (continuous_comp (hPair z) (continuous_comp
    (@real_norm_metric_subtract_continuous R _ NX GX (z.1,z.2))
    (@real_norm_metric_norm_continuous R _ NX GX (z.1-z.2)))).
exact: (@gt_7_12_power_borel R TT (fun p => (NX (p.1-p.2) : M))
  (continuous_borel_function hN) (fun _ => inner_norm_nonnegative hX _) (1-n%:R)).
Qed.

Theorem gt_7_12_order_one_kernel_section_power x p :
  is_borel_function (fun y : T => (real_power (K (x,y)) p : M)).
Proof.
have hSlice : is_borel_function (fun y : T => K (x,y)).
  refine (@borel_function_composition T TT M (fun y : T => ((x : T),y)) K _
    gt_7_12_order_one_kernel_borel).
  apply: continuous_borel_function.
  apply: (@topological_pair_continuous T T T (fun _ => x) id); first exact: cst_continuous.
  by move=> y; exact: cvg_id.
exact: (@gt_7_12_power_borel R T _ hSlice (fun _ => real_power_nonnegative _ _) p).
Qed.
End OrderOneKernel.
