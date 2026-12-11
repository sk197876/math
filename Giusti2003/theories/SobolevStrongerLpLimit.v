(** Giusti (2003), Theorem 3.9(i), p. 94. The Sobolev
    estimate makes the approximating sequence Cauchy at the
    larger exponent. Its limit is the original function, since
    convergence at either exponent implies convergence in measure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureLpConvergence MeasureLpAlmostEquality MeasureConvergenceLimitUniqueness
  MeasurableNormedFunctionUP MeasurableNormedDifference MeasureConvergenceUP MeasureLpMembershipUP PartialNormedArithmetic
  PartialFunctionBasic RealPower ExtendedRealOrderLimit TotalScalarLpUP TotalScalarLpLattice
  TotalScalarLpFiniteSeminorm TotalScalarLpAlmostEquality.
From GT2001 Require Import SobolevLpComplete.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevStrongerLpLimit.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (real_norm_metric_space GS).
Local Notation G := (@total_scalar_function R X).
Local Notation L p f := (total_scalar_lp mu p%:E f).
Local Notation N p f := (finite_total_scalar_lp_norm mu p%:E f).
Local Notation err f g := (fun x : X => f x-g x).
Local Notation Lim p f u := (extended_order_limit (fun j => (N p (err (f j) u))%:E) 0).

Lemma giusti_3_9_lp_limit_in_measure p (f : nat -> X -> R) (u : X -> R) :
  1 <= p -> (forall j, L p (f j)) -> L p u -> Lim p f u ->
  converges_in_measure mu NS (fun j => G (f j)) (G u).
Proof.
move=> hp hf hu hL eps he.
pose d := real_power eps (p/(p+1))^-1.
have hd : 0 < d := real_power_strictly_positive _ he.
have [j hj] := hL.2 d%:E ltac:(by rewrite lte_fin).
exists j=> i hi.
have hMeasF := ((@total_scalar_lp_finite_equivalence R X mu hm p (f i)).1 (hf i)).2.1.
have hMeasU := ((@total_scalar_lp_finite_equivalence R X mu hm p u).1 hu).2.1.
have hMeasD := (@measurable_normed_function_subtract R X R^o NS GS mu hm _ _ hMeasF hMeasU).1.
apply: (@lp_norm_small_gauge R X R^o NS GS mu hm p eps
  (partial_vector_subtract (G (f i)) (G u)) hp he hMeasD).
change (is_true (measure_lp_distance mu NS p (G (f i)) (G u) < d%:E)%E).
rewrite (@gt_scalar_lp_total_distance R X mu hm p hp (f i) u (hf i) hu).
exact: hj i hi.
Qed.

Theorem giusti_3_9_stronger_lp_limit (p q : R) (f : nat -> X -> R) (u : X -> R) :
  1 <= p -> 1 <= q -> L p u -> (forall j, L p (f j) /\ L q (f j)) ->
  Lim p f u ->
  (forall eps, 0 < eps -> exists j, forall n k, (j <= n)%N -> (j <= k)%N ->
    N q (err (f n) (f k)) < eps) ->
  L q u /\ Lim q f u.
Proof.
move=> hp hq hu hf huL hC.
have [v [hv hvL]] := @gt_7_5_total_scalar_lp_complete R X mu hm q hq f (fun j => (hf j).2) hC.
have hL := @giusti_3_9_lp_limit_in_measure p f u hp (fun j => (hf j).1) hu huL.
have hV := @giusti_3_9_lp_limit_in_measure q f v hq (fun j => (hf j).2) hv hvL.
have hMF j := ((@total_scalar_lp_finite_equivalence R X mu hm p (f j)).1 (hf j).1).2.1.
have hMU := ((@total_scalar_lp_finite_equivalence R X mu hm p u).1 hu).2.1.
have hMV := ((@total_scalar_lp_finite_equivalence R X mu hm q v).1 hv).2.1.
have hEq := @convergent_in_measure_limits_almost_equal R X R^o NS GS mu hm
  (fun j => G (f j)) (G v) (G u) hMF hMV hMU hV hL.
have hA : measure_almost_everywhere mu [set x : X | v x=u x].
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hEq)=> x [y [hy hz]].
  by transitivity y.
have hall := (@total_scalar_lp_finite_equivalence R X mu hm q u).2
  (@measure_lp_function_almost_equal R X R^o NS GS mu hm q (G v) (G u)
    ((@total_scalar_lp_finite_equivalence R X mu hm q v).1 hv) hEq).
split=> //.
have e j : N q (err (f j) u) = N q (err (f j) v).
  have hErr : measure_almost_everywhere mu [set x : X | err (f j) u x=err (f j) v x].
    apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hA)=> x hx.
    change (f j x-u x=f j x-v x).
    by rewrite (hx : v x=u x).
  have h1 := @total_scalar_lp_subtract R X mu hm q%:E _ _ (hf j).2 hall.
  have h2 := @total_scalar_lp_subtract R X mu hm q%:E _ _ (hf j).2 hv.
  have h := @total_scalar_lp_norm_almost_equal R X mu hm q%:E _ _ h1 h2 hErr.
  exact: (congr1 fine h).
have eSeq : (fun j => (N q (err (f j) u))%:E) =
    (fun j => (N q (err (f j) v))%:E) by apply: funext=> j; rewrite e.
by rewrite eSeq.
Qed.
End SobolevStrongerLpLimit.
