(** Giusti (2003), section 10.2, equation (10.21).
    Iterate the first-derivative Caccioppoli estimate through
    concentric half-cubes. The ratio of consecutive radii is fixed
    and each step contributes the inverse square of its radius. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals ring.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section BoundaryCaccioppoliIteration.
Variable R : realType.
Variables (ratio C radius : R) (energy : nat -> R -> R).
Hypotheses (hRatio : 0 < ratio < 1) (hC : 0 <= C).
Hypothesis hStep : forall j r, 0 < r -> r <= radius ->
  energy j.+1 (ratio*r) <= (C/r^+2)*energy j r.

Fixpoint giusti_10_21_caccioppoli_constant j : R :=
  if j is i.+1 then (C/(ratio^+i)^+2)*giusti_10_21_caccioppoli_constant i else 1.

Lemma giusti_10_21_caccioppoli_constant_nonnegative j : 0 <= giusti_10_21_caccioppoli_constant j.
Proof.
elim: j=> [|j IH]; first exact: ler01.
by rewrite /= mulr_ge0 // divr_ge0 ?sqr_ge0.
Qed.

Theorem giusti_10_21_iterated_caccioppoli j r : 0 < r -> r <= radius ->
  energy j (ratio^+j*r) <= (giusti_10_21_caccioppoli_constant j/r^+(2*j))*energy 0%N r.
Proof.
move=> hr hMax.
have [hr0 hr1] := andP hRatio.
elim: j=> [|j IH]; first by rewrite expr0 mul1r /= muln0 expr0 divr1 mul1r.
pose rho := ratio^+j*r.
have hRho0 : 0 < rho by rewrite /rho mulr_gt0 ?exprn_gt0.
have hRho : rho <= radius.
  apply: le_trans _ hMax.
  by move: (@ler_wpM2r R r (ltW hr) _ _ (@exprn_ile1 R j ratio (ltW hr0) (ltW hr1))); rewrite mul1r.
have hC0 := divr_ge0 hC (sqr_ge0 rho).
have eRho : ratio^+j.+1*r = ratio*rho by rewrite /rho exprS mulrA.
rewrite eRho.
apply: le_trans (@hStep j rho hRho0 hRho) _.
apply: le_trans (@ler_wpM2l R _ hC0 _ _ IH) _.
have e : (C/rho^+2)*((giusti_10_21_caccioppoli_constant j/r^+(2*j))*energy 0%N r) =
    (giusti_10_21_caccioppoli_constant j.+1/r^+(2*j.+1))*energy 0%N r.
  rewrite /= /rho (exprMn 2) invfM mulnS exprD !invfM.
  ring.
by rewrite e.
Qed.
End BoundaryCaccioppoliIteration.
