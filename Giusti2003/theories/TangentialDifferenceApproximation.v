(** Giusti (2003), section 8.4, p. 274, and Theorem 10.3, p. 352.
    For a fixed tangential step, convergence in quadratic mean
    is preserved by the tangential difference quotient. The same
    statement applies to the approximating gradient fields. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import EuclideanInnerProduct InnerMetric FiniteCoordinates
  EuclideanLebesgueDimensions RealNormUP NormMetric LipschitzUP MeasureUP MeasureRestriction
  PartialFunctionUP PartialFunctionBasic MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP
  VectorDaniellHypotheses ExtendedRealOrderLimit RealScalarOrderLimits RealErrorOrderLimit DifferenceQuotientBasics.
From Giusti2003 Require Import TangentialDifferenceSquareBound.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TangentialApproximation.
Variables (R : realType) (n : nat) (W : lmodType R).
Variable N : W -> R.
Hypothesis hN : is_real_norm N.
Hypothesis hSep : is_separable_normed_space hN.
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n.+1)).
Local Notation T := (real_norm_metric_space hN).
Local Notation normal := (@coordinate_head R n).
Local Notation U := [set x : E | 0 < normal x].
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation mu := (measure_restrict Leb U).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation zero_limit a := (extended_order_limit (fun j => (a j)%:E) 0).
Variable e : E.
Hypothesis hE : normal e = 0.
Variable t : R.
Local Notation D f := (difference_quotient_dir f e t).

Theorem giusti_10_3_tangential_difference_approximation
    (u : E -> W) (v : nat -> E -> W) (a : nat -> R) :
  (forall j, is_measure_measurable_function mu
    (partial_function_total (fun x => (v j x-u x : T)))) ->
  (forall j, Int (fun x => (N (v j x-u x))^+2) (a j)) ->
  zero_limit a ->
  exists b : nat -> R,
    (forall j, Int (fun x => (N (D (v j) x-D u x))^+2) (b j)) /\
    zero_limit b.
Proof.
move=> hMeas hA hZero.
have hDiff j x : D (fun y => v j y-u y) x = D (v j) x-D u x.
  rewrite /difference_quotient_dir -scalerBr.
  by rewrite !opprB !addrA -!(addrAC _ (u x)) addrAC.
have hOut j := @giusti_8_1_tangential_difference_square_bound
  R n W N hN hSep e hE t (fun x => v j x-u x) (a j) (hMeas j) (hA j).
have [b hb] := choice hOut.
exists b; split.
- move=> j; have h := (hb j).1.
  have eF : (fun x => (N (D (fun y => v j y-u y) x))^+2) =
      fun x => (N (D (v j) x-D u x))^+2.
    by apply: funext=> x; rewrite hDiff.
  by rewrite eF in h.
have hErr j : `|b j-0| <= (8*(t^-1)^+2)*a j.
  by rewrite subr0; exact: (hb j).2.
apply: real_integral_error_comparison_limit hErr _.
by move: (real_scalar_order_limit (8*(t^-1)^+2) hZero); rewrite mulr0.
Qed.
End TangentialApproximation.
