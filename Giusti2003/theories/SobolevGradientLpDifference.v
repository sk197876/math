(** Giusti (2003), section 3.3, Theorem 3.9. Strong convergence
    of vector-valued gradients controls both the difference of the
    gradient lengths and the length of the pairwise differences. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal.
From Federer Require Import RealNormUP NormMetric NormMetricContinuity MeasurableFunctionUP MeasureUP MeasureAlmostUP
  TotalScalarLpUP TotalScalarLpLattice TotalScalarLpClosure TotalScalarLpFiniteSeminorm
  FunctionLatticeSeminormUP.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevGradientLpDifference.
Variables (R : realType) (X : choiceType) (V : lmodType R).
Variable NX : V -> R.
Hypothesis hX : is_real_norm NX.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable p : R.
Local Notation L f := (total_scalar_lp mu p%:E f).
Local Notation N f := (finite_total_scalar_lp_norm mu p%:E f).
Local Notation hN := (@finite_total_scalar_lp_norm_laws R X mu hm p%:E).
Local Notation M f := (is_measure_measurable_function mu (total_scalar_function f)).
Local Notation g F := (fun x : X => NX (F x)).
Local Notation err F G := (fun x : X => NX (F x-G x)).

Lemma giusti_3_9_gradient_length_error (F G : X -> V) :
  L (g F) -> L (g G) -> L (err F G) ->
  N (fun x => NX (F x)-NX (G x)) <= N (err F G).
Proof.
move=> hF hG hE.
have hD := @total_scalar_lp_subtract R X mu hm p%:E _ _ hF hG.
apply: (@finite_total_scalar_lp_norm_order R X mu hm p%:E _ _ hD hE)=> x.
rewrite (ger0_norm (real_seminorm_nonnegative hX.1 (F x-G x))).
exact: (@real_norm_change_bound R V NX hX (F x) (G x)).
Qed.

Lemma giusti_3_9_pairwise_gradient_error (F G H : X -> V) :
  M (err F G) -> L (err F H) -> L (err G H) ->
  L (err F G) /\ N (err F G) <= N (err F H)+N (err G H).
Proof.
move=> hM hF hG.
have hA := @total_scalar_lp_add R X mu hm p%:E _ _ hF hG.
have hDom x : `|err F G x| <= `|err F H x+err G H x|.
  have h0 := real_seminorm_nonnegative hX.1 (F x-G x).
  have h1 := real_seminorm_nonnegative hX.1 (F x-H x).
  have h2 := real_seminorm_nonnegative hX.1 (G x-H x).
  rewrite (ger0_norm h0) (ger0_norm (addr_ge0 h1 h2)).
  have e : F x-G x=(F x-H x)+(- (G x-H x)) by rewrite opprB addrA subrK.
  by rewrite e; apply: le_trans (real_seminorm_triangle hX.1 _ _) _; rewrite (real_seminorm_negate hX.1).
have hD := @total_scalar_lp_domination R X mu hm p%:E _ _ hA hM hDom.
split=> //; apply: le_trans _ (function_seminorm_triangle hN hF hG).
exact: (@finite_total_scalar_lp_norm_order R X mu hm p%:E _ _ hD hA hDom).
Qed.
End SobolevGradientLpDifference.
