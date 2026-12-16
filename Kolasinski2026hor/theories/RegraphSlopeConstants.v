(** MK2, Remark 5.2. The exact slope constant and its rational upper bound. *)
From mathcomp Require Import all_boot all_order all_algebra reals lra ring.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section RegraphSlopeConstants.
Variable R : realType.

Definition mk2_regraph_slope_bound (gamma : R) :=
  gamma*(1+Num.sqrt (1+gamma^+2))/(1-gamma^+2).

Lemma mk2_regraph_sqrt_upper (gamma : R) :
  Num.sqrt (1+gamma^+2)<=1+gamma^+2/2.
Proof.
have hG := sqr_ge0 gamma.
have hA : 0<=1+gamma^+2 by lra.
have hB : 0<=1+gamma^+2/2 by have := divr_ge0 hG (ler0n R 2); lra.
rewrite -(@ler_pXn2r R 2%N isT (Num.sqrt (1+gamma^+2)) (1+gamma^+2/2)
  (sqrtr_ge0 _) hB) sqr_sqrtr //.
have hE := sqr_ge0 (gamma^+2/2).
rewrite !expr2 in hE *.
nra.
Qed.

Lemma mk2_regraph_slope_rational_upper (gamma : R) :
  0<=gamma -> gamma<1 ->
  mk2_regraph_slope_bound gamma<=gamma*(4+gamma^+2)/(2-2*gamma^+2).
Proof.
move=> hg hG.
have hSq : gamma^+2<1.
  have he := @ltr_pXn2r R 2%N isT gamma 1 hg (@ler01 R).
  by move: hG; rewrite -he expr1n.
have hD : 0<1-gamma^+2 by rewrite subr_gt0.
have hEqD : 2-2*gamma^+2 = 2*(1-gamma^+2) by ring.
have hDen : 0<2-2*gamma^+2 by rewrite hEqD; exact: mulr_gt0 (ltr0n R 2) hD.
have hBound := mk2_regraph_sqrt_upper gamma.
rewrite /mk2_regraph_slope_bound ler_pdivrMr //.
have he : gamma*(4+gamma^+2)/(2-2*gamma^+2)*(1-gamma^+2)=
    gamma*(4+gamma^+2)/2.
  have hD0 : (1-gamma^+2)!=0 by rewrite gt_eqF.
  have h2 : (2:R)!=0 by rewrite pnatr_eq0.
  have hDen0 : (2-2*gamma^+2)!=0 by rewrite gt_eqF.
  by field; rewrite ?hD0 ?h2 ?hDen0.
rewrite he.
apply: le_trans (ler_wpM2l hg (lerD (lexx 1) hBound)) _.
have he' : gamma*(1+(1+gamma^+2/2)) = gamma*(4+gamma^+2)/2.
  by field; rewrite ?pnatr_eq0.
by rewrite he'.
Qed.

Lemma mk2_regraph_slope_quotient (gamma : R) :
  0<=gamma -> gamma<1 ->
  (gamma*(1+(Num.sqrt (1+gamma^+2))^-1))/
    ((1-gamma^+2)/Num.sqrt (1+gamma^+2)) = mk2_regraph_slope_bound gamma.
Proof.
move=> hg hG.
have hD : 0<Num.sqrt (1+gamma^+2).
  rewrite sqrtr_gt0; have h0 := sqr_ge0 gamma; lra.
have hD' : 0<1-gamma^+2.
  rewrite subr_gt0.
  have he := @ltr_pXn2r R 2%N isT gamma 1 hg (@ler01 R).
  by move: hG; rewrite -he expr1n.
by rewrite /mk2_regraph_slope_bound; field; rewrite ?gt_eqF.
Qed.
End RegraphSlopeConstants.
