(** Giusti (2003), §8.4, p. 274, and Theorem 10.3, p. 352.
    The values of the squared-cutoff tangential tests converge
    in quadratic mean for every fixed difference step. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP NormMetric VectorDaniellHypotheses
  FiniteCoordinates DifferenceQuotientBasics EuclideanLebesgueDimensions MeasureUP MeasureRestriction
  MeasureIntegralUP MeasureIntegralGraphEquivalence
  PartialFunctionBasic MeasurableFunctionUP MeasurableGraphEquivalence MeasurableNormPower PartialNormPower
  VectorDaniellPairingMeasurability RealPower RealPowerContinuity SummableRealFunctionUP LatticeL1ApproximationLaws
  ExtendedRealOrderTopology ExtendedRealOrderLimit RealErrorOrderLimit.
From Giusti2003 Require Import TangentialDifferenceTest TangentialDifferenceApproximation
  DifferenceQuotientCoefficients.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TangentialValueClosure.
Variables (R : realType) (n : nat) (Y : lmodType R).
Variable NY : Y -> R.
Hypothesis hNY : is_real_norm NY.
Hypothesis hSep : is_separable_normed_space hNY.
Local Notation X := (R_n R n.+1).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n.+1)).
Local Notation TY := (real_norm_metric_space hNY).
Local Notation normal := (@coordinate_head R n).
Local Notation U := [set x : E | 0 < normal x].
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R n.+1) U).
Local Notation It f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation Lim0 a := (extended_order_limit (fun j => (a j)%:E) 0).
Local Notation My f := (is_measure_measurable_function mu (partial_function_total (f : E -> TY))).
Variables (e : X) (t : R) (zeta : X -> R).
Hypothesis hE : normal e = 0.
Hypothesis hZeta : forall x, `|zeta x| <= 1.
Local Notation d f := (difference_quotient_dir f e t).
Local Notation cut f := (fun x : X => (zeta x)^+2 *: f x).
Local Notation test f := (giusti_10_3_tangential_test e zeta f t).

Theorem giusti_10_3_squared_cutoff_value_limit (u : X -> Y)
    (u_j : nat -> X -> Y) (a : nat -> R) :
  (forall j, My (fun x => u_j j x-u x)) ->
  (forall j, It (fun x => (NY (u_j j x-u x))^+2) (a j)) ->
  (forall j, My (fun x => cut (d (u_j j)) x-cut (d u) x)) ->
  Lim0 a ->
  exists c : nat -> R,
    (forall j, It (fun x => (NY (cut (d (u_j j)) x-cut (d u) x))^+2) (c j)) /\ Lim0 c.
Proof.
move=> hU hA hCut hLA.
have [b [hB hLB]] := @giusti_10_3_tangential_difference_approximation R n Y NY hNY
  hSep e hE t u u_j a hU hA hLA.
have hSquare j : exists q, It (fun x => (NY (cut (d (u_j j)) x-cut (d u) x))^+2) q /\
    `|q| <= b j.
  have hPower := @measurable_norm_positive_power R E Y NY hNY mu hm 2
    (partial_function_total (fun x => (cut (d (u_j j)) x-cut (d u) x : TY))) (@ltr0n R 2) (hCut j).
  have hMeas : is_measure_measurable_function mu
      (real_total_integrand (fun x => (NY (cut (d (u_j j)) x-cut (d u) x))^+2)).
    apply: (@measurable_function_graph_equivalent R E (extended_real_line R) mu _ _ _ hPower)=> x z.
    rewrite real_total_integrand_graph /partial_norm_power /=.
    change ((exists w : Y, cut (d (u_j j)) x-cut (d u) x = w /\
      (real_power (NY w) 2)%:E = z) <-> ((NY (cut (d (u_j j)) x-cut (d u) x))^+2)%:E = z).
    have hh := @real_power_two R (NY (cut (d (u_j j)) x-cut (d u) x))
      (real_seminorm_nonnegative hNY.1 _).
    split.
    - by move=> [w [<- hw]]; rewrite -hh.
    move=> hz; exists (cut (d (u_j j)) x-cut (d u) x); split=> //.
    by rewrite hh.
  apply: (@real_total_dominated_integral R E mu hm _ _ _ hMeas (hB j))=> x.
  have hEq : cut (d (u_j j)) x-cut (d u) x = ((zeta x)^+2) *: (d (u_j j) x-d u x).
    by rewrite -scalerBr.
  rewrite (ger0_norm (sqr_ge0 _)) hEq (real_seminorm_scale hNY.1) normrX.
  have hZ1 : `|zeta x|^+2 <= 1.
    by move: (hZeta x); rewrite -(ler_sqr (normr_ge0 _) (@ler01 R)) expr1n.
  have hn := real_seminorm_nonnegative hNY.1 (d (u_j j) x-d u x).
  have hl := ler_wpM2r hn hZ1.
  rewrite mul1r in hl.
  have hn0 : 0 <= `|zeta x|^+2*NY (d (u_j j) x-d u x) by rewrite mulr_ge0 ?sqr_ge0.
  by rewrite (ler_sqr hn0 hn).
have [q hQ] := choice hSquare.
have hQL : Lim0 q.
  apply: (@real_integral_error_comparison_limit R q b 0); last exact: hLB.
  by move=> j; rewrite subr0; exact: (hQ j).2.
by exists q; split=> // j; exact: (hQ j).1.
Qed.

Theorem giusti_10_3_tangential_value_closure (u : X -> Y)
    (u_j : nat -> X -> Y) (a : nat -> R) :
  (forall j, My (fun x => u_j j x-u x)) ->
  (forall j, It (fun x => (NY (u_j j x-u x))^+2) (a j)) ->
  (forall j, My (fun x => cut (d (u_j j)) x-cut (d u) x)) ->
  Lim0 a ->
  exists c : nat -> R,
    (forall j, It (fun x => (NY (test (u_j j) x-test u x))^+2) (c j)) /\ Lim0 c.
Proof.
move=> hU hA hCut hLA.
have [q [hq hQL]] := @giusti_10_3_squared_cutoff_value_limit u u_j a hU hA hCut hLA.
exact: (@giusti_10_3_tangential_difference_approximation R n Y NY hNY hSep e hE (-t)
  (cut (d u)) (fun j => cut (d (u_j j))) q hCut hq hQL).
Qed.
End TangentialValueClosure.
