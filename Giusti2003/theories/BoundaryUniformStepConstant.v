(** Giusti (2003), Proposition 10.1, pp. 350–351, and (10.11).
    Collect the squared cutoff error, coefficient error and load
    bounds with a constant independent of the tangential step. *)
From mathcomp Require Import all_boot all_order all_algebra reals lra ring.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section BoundaryUniformStepConstant.
Variable R : realType.

Lemma giusti_10_3_uniform_step_bound (a b z c f g L J U h : R) :
  0 <= a -> 0 <= b -> 0 <= f -> 0 <= g ->
  z^+2 <= J^+2*U -> c^+2 <= L^+2*U ->
  h <= a*z^+2+b*(c+(Num.sqrt f+Num.sqrt g))^+2 ->
  h <= (a*J^+2+3*b*L^+2)*U+3*b*(f+g).
Proof.
move=> ha hb hf hg hZ hC hH.
pose u := Num.sqrt f.
pose v := Num.sqrt g.
have e : 3*(c^+2+u^+2+v^+2)-(c+(u+v))^+2 =
    (c-u)^+2+(c-v)^+2+(u-v)^+2 by ring.
have hSum : (c+(u+v))^+2 <= 3*(c^+2+f+g).
  rewrite -[f](sqr_sqrtr hf) -[g](sqr_sqrtr hg) -/u -/v.
  by rewrite -subr_ge0 e !addr_ge0 ?sqr_ge0.
have h3 : 0 <= (3:R) by rewrite ler0n.
have hE := @ler_wpM2l R 3 h3 _ _ (lerD (lerD hC (lexx f)) (lexx g)).
apply: le_trans hH _.
have hLeft := @ler_wpM2l R a ha _ _ hZ.
have hRight := @ler_wpM2l R b hb _ _ (le_trans hSum hE).
apply: le_trans (lerD hLeft hRight) _.
have -> : a*(J^+2*U)+b*(3*(L^+2*U+f+g)) =
    (a*J^+2+3*b*L^+2)*U+3*b*(f+g) by ring.
exact: lexx.
Qed.
End BoundaryUniformStepConstant.
