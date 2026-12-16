(** Kolasiński, Lemma 10.13(1). The order-one cylinder has
    enough mass to contain a point with small vertical error from
    the limit polynomial. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralGraphEquivalence RestrictedIntegralIdentity NonnegativeIntegralSetBound
  PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDyadicWitness.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Variables (A B : set X) (h : X -> R).
Variables (m k : nat) (r C eta w : R).
Local Notation q := (m+2*k.+1)%N.
Local Notation bound := (Num.sqrt (2*C/eta)*r^+k.+1).

Theorem mk2_10_13_comparison_dyadic_cylinder_point :
  is_measure mu -> measure_measurable mu A -> B `<=` A ->
  0 < r -> 0 < C -> 0 < eta -> ((eta*r^+m)%:E <= mu B)%E ->
  (forall z, B z -> 0 <= h z) ->
  is_measure_subset_integral mu A (real_total_integrand (fun z => (h z)^+2)) w%:E ->
  w <= C*r^+q -> exists z, B z /\ h z <= bound.
Proof.
move=> measure_mu measurable_A inside r0 C0 eta0 lower nonnegative I_h upper.
case: (pselect (exists z, B z /\ h z <= bound))=> // none.
pose nu := measure_restrict mu A.
have measure_nu := measure_restrict_is_measure measure_mu A.
have mass : nu B = mu B.
  rewrite /nu /measure_restrict; congr (mu _).
  by apply/seteqP; split=> z; [case|move=> Bz; split; [exact: inside|]].
have finite := (@restricted_integral_zero_extension_iff R X mu measure_mu A _ w%:E measurable_A).2 I_h.
pose f z : \bar R := ((h z)^+2)%:E.
have integral : is_measure_integral nu (partial_function_total f) w%:E.
  apply: (@measure_integral_graph_equivalent R X nu _ _ _ _ finite)=> z y.
  by rewrite real_total_integrand_graph.
have bound0 : 0 < bound.
  by rewrite mulr_gt0 ?exprn_gt0 // sqrtr_gt0 divr_gt0 ?mulr_gt0 ?ltr0n.
have above z : B z -> ((bound^+2)%:E <= f z)%E.
  move=> Bz; rewrite /f lee_fin.
  have lt_h : bound < h z.
    rewrite ltNge; apply/negP=> small.
    by apply: none; exists z.
  exact: (@lerXn2r R 2 _ _ (ltW bound0) (nonnegative z Bz) (ltW lt_h)).
have compare := @nonnegative_integral_arbitrary_set_bound R X nu measure_nu f B (bound^+2) w%:E
  (fun z => ltac:(by rewrite /f lee_fin sqr_ge0)) (exprn_gt0 2 bound0) above integral.
rewrite mass in compare.
have c0 : (0 <= (bound^+2)%:E)%E by rewrite lee_fin sqr_ge0.
have mass_bound := le_trans (lee_wpmul2l c0 lower) compare.
rewrite -EFinM lee_fin in mass_bound.
have factor : bound^+2*(eta*r^+m) = 2*(C*r^+q).
  have cpos : 0 <= 2*C/eta by rewrite divr_ge0 ?mulr_ge0 ?ler0n ?ltW.
  have radius_power : r^+q = r^+m*(r^+k.+1)^+2 by rewrite exprD [(2*k.+1)%N]mulnC exprM.
  rewrite exprMn (sqr_sqrtr cpos) radius_power.
  have regroup : (2*C/eta*(r^+k.+1)^+2)*(eta*r^+m) =
      (2*C/eta*eta)*(r^+m*(r^+k.+1)^+2) by ring.
  have cancel : 2*C/eta*eta = 2*C by rewrite divfK ?lt0r_neq0.
  rewrite regroup cancel; ring.
rewrite factor in mass_bound.
have positive := mulr_gt0 C0 (exprn_gt0 q r0).
have one_two : (1:R) < 2 by rewrite ltr1n.
have impossible : C*r^+q < 2*(C*r^+q) by have scale := ltr_pM2r positive; rewrite -{1}(mul1r (C*r^+q)) scale.
by move: (le_trans mass_bound upper); rewrite leNgt impossible.
Qed.

End ComparisonDyadicWitness.
