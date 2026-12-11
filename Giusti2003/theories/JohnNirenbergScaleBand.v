(** Giusti (2003), Lemma 2.3, p. 61.
    Choose the last stopping scale above the given average, using the
    first scale at which the positive stopping thresholds fall below it. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals lra.
From Federer Require Import GeometricPowerBounds.
From Giusti2003 Require Import JohnNirenbergScales.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section ScaleBand.
Variable R : realType.
Variable q : R.
Hypothesis hq : 1 < q.
Variable n : nat.
Local Notation lam := (giusti_jn_lambda q).
Local Notation tau := (giusti_jn_tau q n).
Local Notation beta k := ((q^-1)^+k).

Lemma giusti_jn_tau_le_geometric k : tau k <= beta k.
Proof.
have h2 : (1:R) <= 2 by rewrite ler1n.
have hq0 := lt_trans ltr01 hq.
have hL := @giusti_jn_lambda_positive R q hq k.
have hL1 := @giusti_jn_lambda_ge_one R q hq k.
pose D := (2:R)^+(n+k*n.+1).
pose Q := q^+k.
have hD1 : 1 <= D by apply: exprn_ege1.
have hD : 0 < D := lt_le_trans ltr01 hD1.
have hQ : 0 < Q := exprn_gt0 k hq0.
have hDQ := mulr_gt0 hD hQ.
have h1 : Q <= D*Q by rewrite -{1}[Q]mul1r ler_pM2r.
have h2' : D*Q <= D*Q*lam k by rewrite -{1}[D*Q]mulr1 ler_pM2l.
rewrite /giusti_jn_tau exprVn.
change ((D*Q*lam k)^-1 <= Q^-1).
rewrite lef_pV2.
- exact: le_trans h1 h2'.
- exact: mulr_gt0 hDQ hL.
exact hQ.
Qed.

Lemma giusti_jn_tau_eventually_below (d sigma : R) :
  0 < sigma -> 0 < d -> exists k : nat, sigma*tau k < d.
Proof.
move=> hs hd.
have [k hk] := @geometric_powers_unbounded R q (sigma/d) hq.
exists k.
apply: le_lt_trans (@ler_wpM2l R sigma (ltW hs) _ _ (giusti_jn_tau_le_geometric k)) _.
have hq0 := lt_trans ltr01 hq.
have hQ := exprn_gt0 k hq0.
rewrite exprVn ltr_pdivrMr //.
by move: hk; rewrite ltr_pdivrMr // mulrC.
Qed.

Theorem giusti_2_3_scale_band (d sigma : R) :
  0 < sigma -> 0 < d -> d <= sigma*tau 0 ->
  exists k : nat, sigma*tau k.+1 < d <= sigma*tau k.
Proof.
move=> hs hd h0.
have hEx := giusti_jn_tau_eventually_below hs hd.
have [k hk hMin] := ex_minnP hEx.
case: k hk hMin=> [|k] hk hMin.
- by move: (lt_le_trans hk h0); rewrite ltxx.
exists k; apply/andP; split=> //.
rewrite leNgt; apply/negP=> hDrop.
by move: (hMin k hDrop); rewrite ltnn.
Qed.
End ScaleBand.
