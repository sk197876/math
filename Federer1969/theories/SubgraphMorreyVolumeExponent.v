(** Federer (1969), 4.5.15, p. 511. The volume factor in
    Hölder's inequality has exponent 1-1/p. The normalized
    integral of the gradient and density gives exactly the
    coefficient and growth exponent required by 4.3.10. *)
From mathcomp Require Import all_boot all_order all_algebra reals lra ring.
From Federer Require Import RealPower RealPowerDivision RealPowerSuccessor
  RealPowerNaturalHausdorff.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [subgraph_morrey_ball_scaling]: the displayed
    ball estimate in Federer 4.5.15, p. 511, with the
    normalized coefficient used in the estimate of 4.3.10. *)
Lemma subgraph_morrey_ball_scaling (R : realType) (n : nat) (p A D r : R) :
  (0 < n)%N -> n%:R < p -> 0 < A -> 0 <= D -> 0 < r ->
  let delta := 1-n%:R/p in
  real_power D p^-1 * real_power (A*r^+n) (1-p^-1) =
    A * real_power (D/A) p^-1 * real_power r (n%:R-1+delta).
Proof.
move=> hn hp hA hD hr delta.
have hN : 0 < (n%:R:R) by rewrite ltr0n.
have hp0 : 0 < p := lt_trans hN hp.
have hN1 : 1 <= (n%:R:R) by change ((1%:R:R)<=n%:R); rewrite ler_nat.
have hp1 : 1 < p := le_lt_trans hN1 hp.
have hQ : 0 < 1-p^-1.
  by rewrite subr_gt0 -(div1r p) ltr_pdivrMr ?mul1r.
have hRad : real_power (r^+n) (1-p^-1) = real_power r (n%:R-1+delta).
  rewrite -(@real_power_natural_exponent R r n (ltW hr)).
  rewrite real_power_positive_iterate ?ltW //.
  by congr (real_power _ _); rewrite /delta; ring.
have eA : real_power A (1-p^-1)=A / real_power A p^-1.
  have hAn : real_power A p^-1 != 0 := lt0r_neq0 (@real_power_strictly_positive R A p^-1 hA).
  apply: (mulIf hAn).
  rewrite (divfK hAn) -(@real_power_add_exponents_positive R A (1-p^-1) p^-1 hA) subrK.
  by rewrite real_power_one_exponent ?ltW.
rewrite real_power_product ?exprn_ge0 ?ltW // hRad eA real_power_division //.
ring.
Qed.
