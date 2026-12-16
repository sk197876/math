(** MK2, Lemma 6.11. The Lp approximations of the Sobolev
    solution have the quadratic moments used by the variational
    Laplace and divergence estimates. This is the finite-measure
    Hölder bound, with its constant retained. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  PartialFunctionBasic ExtendedPositivePower SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpNormLaws TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP FiniteLpLowerLimitFiniteness
  RealPower RealPowerNaturalHausdorff ExtendedRealOrderLimit RealScalarOrderLimits
  ExtendedPositivePowerLimit RealErrorOrderLimit.
From Giusti2003 Require Import StampacchiaFiniteMeasureInclusion.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletQuadraticApproximation.
Variables (R : realType) (E : choiceType) (mu : set E -> \bar R).
Hypothesis hm : is_measure mu.
Variables p mass : R.
Hypotheses (hp : 2 <= p) (hMass0 : 0 <= mass) (hMass : mu setT=mass%:E).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).

Local Lemma mk2_6_11_power_integral (q : R) (f : E -> R) :
  total_scalar_lp mu q%:E f -> (forall x, 0 <= f x) ->
  Int (fun x => real_power (f x) q) (real_power (finite_total_scalar_lp_norm mu q%:E f) q).
Proof.
move=> hf hf0.
have h := @nonnegative_total_lp_power_integral R E mu hm q f hf hf0.
apply: (measure_integral_graph_equivalent _ h)=> x z.
by rewrite real_total_integrand_graph /extended_positive_power.
Qed.

Local Lemma mk2_6_11_finite_lp_norm_nonnegative (q : R) (f : E -> R) :
  total_scalar_lp mu q%:E f -> 0 <= finite_total_scalar_lp_norm mu q%:E f.
Proof.
move=> hf.
exact: (@function_seminorm_nonnegative R E (total_scalar_lp mu q%:E)
  (finite_total_scalar_lp_norm mu q%:E) (@finite_total_scalar_lp_norm_laws R E mu hm q%:E) f hf).
Qed.

Theorem mk2_6_11_quadratic_moment_bound :
  exists K, 0 <= K /\ forall f : E -> R, L f -> (forall x, 0 <= f x) ->
    exists a, Int (fun x => (f x)^+2) a /\ 0 <= a <= K*(N f)^+2.
Proof.
have [->|hNe] := eqVneq p 2.
- exists 1; split=> // f hf hf0.
  have h := @mk2_6_11_power_integral 2 f hf hf0.
  have e : (fun x => real_power (f x) 2) = (fun x => (f x)^+2).
    by apply: funext=> x; rewrite (@real_power_natural_exponent R (f x) 2 (hf0 x)).
  pose n2 := finite_total_scalar_lp_norm mu (2:R)%:E f.
  have hNorm : 0 <= n2 := mk2_6_11_finite_lp_norm_nonnegative hf.
  rewrite e (@real_power_natural_exponent R n2 2 hNorm) in h.
  by exists (n2^+2); split=> //; rewrite mul1r sqr_ge0 lexx.
have hp2 : 2 < p by rewrite lt_neqAle eq_sym hNe hp.
have hp0 : 0 < p := lt_trans (ltr0n R 2) hp2.
pose K := real_power mass (1-2/p).
exists K; split; first exact: real_power_nonnegative.
move=> f hf hf0.
have hNorm : 0 <= N f := mk2_6_11_finite_lp_norm_nonnegative hf.
have hP : Int (fun x => real_power (f x) p) (real_power (N f) p) :=
  @mk2_6_11_power_integral p f hf hf0.
have [a [ha0 [ha hA]]] := @giusti_2_14_lower_moment_bound R E mu hm f mass 2 p _
  hMass0 hMass (ltr0n R 2) hp2 hf0 hP.
have e : (fun x => real_power (f x) 2) = (fun x => (f x)^+2).
  by apply: funext=> x; rewrite (@real_power_natural_exponent R (f x) 2 (hf0 x)).
rewrite e in ha.
exists a; split=> //; rewrite ha0 /=.
have hExp : 0 < 2/p by rewrite divr_gt0 ?ltr0n.
have hEq : real_power (real_power (N f) p) (2/p)=(N f)^+2.
  rewrite (real_power_positive_iterate hNorm hp0 hExp) mulrC divfK ?gt_eqF //.
  exact: (@real_power_natural_exponent R (N f) 2 hNorm).
by move: hA; rewrite hEq mulrC.
Qed.

Theorem mk2_6_11_quadratic_moments_tend_to_zero (f : nat -> E -> R) :
  (forall j, L (f j)) -> (forall j x, 0 <= f j x) -> Lim (fun j => N (f j)) ->
  exists a : nat -> R, (forall j, Int (fun x => (f j x)^+2) (a j)) /\ Lim a.
Proof.
move=> hf hf0 hLim.
have [K [hK hBound]] := mk2_6_11_quadratic_moment_bound.
have [a ha] := choice (fun j => hBound _ (hf j) (hf0 j)).
exists a; split; first by move=> j; exact: (ha j).1.
have hN j : 0 <= N (f j) := mk2_6_11_finite_lp_norm_nonnegative (hf j).
have hSquare := @extended_positive_power_order_limit R (fun j => (N (f j))%:E) 0 2
  (fun j => ltac:(by rewrite lee_fin)) (lexx _) (ltr0n R 2) hLim.
have e : (fun j => extended_positive_power (N (f j))%:E 2) = (fun j => ((N (f j))^+2)%:E).
  by apply: funext=> j; rewrite /extended_positive_power (@real_power_natural_exponent R _ 2 (hN j)).
rewrite e extended_positive_power_zero ?ltr0n // in hSquare.
have hR := real_scalar_order_limit K hSquare.
rewrite mulr0 in hR.
apply: (@real_integral_error_comparison_limit R a (fun j => K*(N (f j))^+2) 0 _ hR)=> j.
by rewrite subr0 (ger0_norm (andP (ha j).2).1); exact: (andP (ha j).2).2.
Qed.
End DirichletQuadraticApproximation.
