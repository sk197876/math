(** Giusti (2003), Proposition 10.1 and Theorem 10.3, pp. 350–353.
    Restrict quadratic convergence of the smooth cutoff gradients to
    the patch on which the coefficients are frozen. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import InnerProductUP InnerMetric InnerNorm MeasureUP
  MeasureRestriction PartialFunctionBasic MeasurableFunctionUP MeasureIntegralUP
  SummableRealFunctionUP RadialHolderExtensionPolar ExtendedRealOrderLimit RealErrorOrderLimit.
From Giusti2003 Require Import BoundarySquareRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryPatchMeanConvergence.
Variables (R : realType) (X : choiceType) (H : lmodType R).
Variable dot : H -> H -> R.
Hypothesis hDot : is_inner_product dot.
Local Notation N := (inner_norm hDot).
Local Notation T := (inner_metric_space hDot).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variables (A B : set X).
Hypotheses (hBA : B `<=` A) (hB : measure_measurable mu B).
Local Notation nu := (measure_restrict mu A).
Local Notation rho := (measure_restrict mu B).
Local Notation hRho := (measure_restrict_is_measure hm B).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation M gamma P := (is_measure_measurable_function gamma (partial_function_total (P : X -> T))).
Local Notation Sq P := (fun x => (N (P x))^+2).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).

Theorem giusti_10_3_square_error_limit_restrict (P : nat -> X -> H) (a : nat -> R) :
  (forall j, M nu (P j) /\ I nu (Sq (P j)) (a j)) -> Lim a ->
  exists b : nat -> R,
    (forall j, M rho (P j) /\ I rho (Sq (P j)) (b j) /\ 0 <= b j <= a j) /\ Lim b.
Proof.
move=> hA hLim.
have hLocal j : exists b, M rho (P j) /\ I rho (Sq (P j)) b /\ 0 <= b <= a j.
  have [hM [b [hb hBnd]]] := @giusti_10_3_square_moment_restrict R X H dot hDot mu hm
    A B hBA hB (P j) (a j) (hA j).1 (hA j).2.
  have h := @total_integral_nonnegative R X rho (Sq (P j)) b%:E hRho (fun x => sqr_ge0 _) hb.
  rewrite lee_fin in h.
  by exists b; rewrite h hBnd.
have [b hb] := choice hLocal.
exists b; split=> //.
have hE j : `|b j-0| <= a j by rewrite subr0 (ger0_norm (andP (hb j).2.2).1); exact: (andP (hb j).2.2).2.
exact: (@real_integral_error_comparison_limit R b a 0 hE hLim).
Qed.
End BoundaryPatchMeanConvergence.
