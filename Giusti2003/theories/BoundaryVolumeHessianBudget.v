(** Giusti (2003), Proposition 10.3, p. 359. Combine the
    first-gradient bound with the cutoff derivative in
    the local Hessian estimate. The two powers of the
    radius cancel. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals ring.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section BoundaryVolumeHessianBudget.
Variable R : realType.
Variables (B1 B2 D P S C L : R).
Hypotheses (hB1 : 0 <= B1) (hB2 : 0 <= B2) (hD : 0 <= D)
  (hP : 0 <= P) (hS : 0 <= S) (hC : 0 <= C).
Local Notation T := (D*(B1*L^+2*C+B2)).
Local Notation K := (2*T+P*(1+S*(2*T))).

Theorem giusti_10_35_volume_hessian_budget :
  0 <= K /\
  forall r b g w : R, 0 < r -> 0 <= g -> b <= C*r^+2*g ->
    let t := D*(B1*(L/r)^+2*b+B2*g) in
    w <= 2*t+P*(g+S*(2*t)) -> w <= K*g.
Proof.
have h2 : 0 <= (2:R) by rewrite ler0n.
have hT : 0 <= T := mulr_ge0 hD
  (addr_ge0 (mulr_ge0 (mulr_ge0 hB1 (sqr_ge0 L)) hC) hB2).
have h2T := mulr_ge0 h2 hT.
split; first exact: addr_ge0 h2T (mulr_ge0 hP (addr_ge0 ler01 (mulr_ge0 hS h2T))).
move=> r b g w hr hg hb t hW.
have hR : B1*(L/r)^+2*C*r^+2*g = (B1*L^+2*C)*g.
  rewrite !exprMn.
  have e : B1*(L^+2*(r^-1)^+2)*C*r^+2*g =
      ((r^-1)^+2*r^+2)*(B1*L^+2*C*g) by ring.
  by rewrite e -exprMn mulVf ?gt_eqF // expr1n mul1r.
have ht : t <= T*g.
  pose A := B1*(L/r)^+2.
  have hA : 0 <= A := mulr_ge0 hB1 (sqr_ge0 _).
  have h := @ler_wpM2l R A hA _ _ hb.
  have e : A*(C*r^+2*g)=A*C*r^+2*g by ring.
  rewrite e /A hR in h.
  have e1 : T*g=D*((B1*L^+2*C)*g+B2*g) by ring.
  rewrite /t e1.
  exact: (@ler_wpM2l R D hD _ _ (lerD h (lexx _))).
apply: le_trans hW _.
have e : K*g = 2*(T*g)+P*(g+S*(2*(T*g))) by ring.
rewrite e.
have h := @ler_wpM2l R (2:R) h2 _ _ ht.
exact: lerD h (@ler_wpM2l R P hP _ _ (lerD (lexx g) (@ler_wpM2l R S hS _ _ h))).
Qed.
End BoundaryVolumeHessianBudget.
