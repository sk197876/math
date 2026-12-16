(** O'Neil (1963), Theorem 2.6. The actual order-one power
    kernel, with its value at the origin, and its near and far
    parts are Borel functions. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology num_normedtype pseudometric_normed_Zmodule.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  RealMetricBackground RealPower BorelFunctionUP BorelFunctionBasic BorelFiniteRealProduct TopologicalBorel BorelFamilyBasic
  CharacteristicBorel CharacteristicFunctionUP CharacteristicFunctionSealed TopologicalProductMaps
  EssentialKernelRadialPowerIntegral TotalScalarCutoff.
From GT2001 Require Import PotentialKernelPower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma oneil_borel_real_cutoff (R : realType) (X : topologicalType) (A : set X) (f : X -> real_line_metric R) :
  borel_set A -> is_borel_function f ->
  is_borel_function (total_scalar_cutoff A f : X -> real_line_metric R).
Proof.
move=> borel_A borel_f.
pose indicator := @CharacteristicFunction.value R X A.
have indicator_law := @CharacteristicFunction.laws R X A.
have indicator_borel := (@borel_iff_characteristic_borel R X A).1 borel_A.
have equal : total_scalar_cutoff A f = (fun x => f x*indicator x).
  apply: funext=> x; case: (pselect (A x))=> Ax.
  - by rewrite (total_scalar_cutoff_on _ Ax) /indicator (characteristic_on_set indicator_law Ax) mulr1.
  by rewrite (total_scalar_cutoff_off _ Ax) /indicator (characteristic_off_set indicator_law Ax) mulr0.
rewrite equal.
exact: (@borel_finite_real_product R X f indicator borel_f indicator_borel).
Qed.

Section EuclideanOrderOneKernelBorel.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation E := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation Y := (real_line_metric R).
Local Notation p := (1-m%:R : R).
Local Notation kernel := (fun x : E => (real_power (N x) p : Y)).
Local Notation near r := (@essential_kernel_ball_power_integrand R m p r).
Local Notation far r := (fun x : E => kernel x-near r x).
Local Notation B r := [set x : E | 0 < N x <= r].

Theorem oneil_2_6_order_one_kernel_borel : is_borel_function kernel.
Proof.
have pair : continuous (fun x : E => (x,(0:E))).
  apply: (@topological_pair_continuous E E E id (fun _ => 0)); first by move=> x; exact: cvg_id.
  exact: cst_continuous.
have result := borel_function_composition (continuous_borel_function pair) (@gt_7_12_order_one_kernel_borel R m).
have equal : (fun x : E => (real_power (N (x-0)) p : Y)) = kernel.
  by apply: funext=> x; rewrite subr0.
change (is_borel_function (fun x : E => (real_power (N (x-0)) p : Y))) in result.
by rewrite equal in result.
Qed.

Theorem oneil_2_6_order_one_kernel_parts_borel (r : R) :
  is_borel_function (near r : E -> Y) /\ is_borel_function (far r : E -> Y).
Proof.
have borel_kernel := oneil_2_6_order_one_kernel_borel.
have borel_B : borel_set (B r).
  have continuous_N : continuous (fun x : E => (N x : Y)).
    exact: (@norm_continuous R E).
  have open_pos : open [set x : E | 0 < N x].
    exact: (continuousP _).1 continuous_N _ (@open_gt R 0).
  have closed_bound : closed [set x : E | N x <= r].
    change (closed ((fun x : E => (N x : Y)) @^-1` [set t : Y | t <= r])).
    apply: preimage_closed; last exact: closed_le.
    by move=> x _; exact: (continuous_N x).
  have B_eq : B r = [set x : E | 0 < N x] `&` [set x : E | N x <= r].
    apply/seteqP; split=> x.
    - by move/andP.
    by move=> [l u]; apply/andP; split.
  rewrite B_eq.
  exact: (borel_family_binary_intersection (borel_sets_family E) (open_borel_set open_pos) (closed_borel_set closed_bound)).
have near_eq : total_scalar_cutoff (B r) kernel = near r.
  apply: funext=> x; case: (pselect (B r x))=> at_x.
  - have pos : 0 < N x <= r := at_x.
    by rewrite (total_scalar_cutoff_on _ at_x) /essential_kernel_ball_power_integrand pos.
  have outside : ~~ (0 < N x <= r) by apply/negP.
  by rewrite (total_scalar_cutoff_off _ at_x) /essential_kernel_ball_power_integrand (negPf outside).
have far_eq : total_scalar_cutoff (~` (B r)) kernel = far r.
  apply: funext=> x; rewrite -near_eq.
  case: (pselect (B r x))=> at_x.
  - have outside : ~ (~` (B r)) x by move=> off; exact: off at_x.
    by rewrite (total_scalar_cutoff_on _ at_x) (total_scalar_cutoff_off _ outside) subrr.
  have outside : (~` (B r)) x := at_x.
  by rewrite (total_scalar_cutoff_off _ at_x) (total_scalar_cutoff_on _ outside) subr0.
split.
- rewrite -near_eq; exact: oneil_borel_real_cutoff borel_B borel_kernel.
rewrite -far_eq; exact: oneil_borel_real_cutoff (borel_set_complement borel_B) borel_kernel.
Qed.

End EuclideanOrderOneKernelBorel.
