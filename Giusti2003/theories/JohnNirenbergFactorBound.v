(** Giusti (2003), Lemma 2.3, p. 61.
    The finite products A_k of the induction constants are bounded.
    Taking logarithms reduces the bound to two geometric prefix sums. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals lra ring.
From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws
  RealPower RealPowerLogarithm WeierstrassGeometricPrefix.
From Giusti2003 Require Import JohnNirenbergInductionFactors.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section PrefixBounds.
Variable R : realType.

Lemma giusti_jn_shifted_geometric (v : R) k :
  0 <= v -> v < 1 -> (\sum_(i<k) v^+i.+1) <= 1/(1-v).
Proof.
move=> hv h1.
apply: le_trans _ (@weierstrass_geometric_prefix R v k hv h1).
apply: ler_sum=> i _.
exact: (@ler_wiXn2l R v hv (ltW h1) i.+1 i (leqnSn i)).
Qed.

Lemma giusti_jn_weighted_geometric (v : R) k :
  0 < v -> v < 1 ->
  (\sum_(i<k) (i.+1)%:R*(v*v)^+i.+1) <= (1/(1-v))^+2.
Proof.
move=> hv h1.
pose C := 1/(1-v).
have hC : 0 <= C by rewrite /C divr_ge0 // subr_ge0 ltW.
have hW j : j%:R*v^+j <= C.
  apply: le_trans _ (@weierstrass_geometric_prefix R v j (ltW hv) h1).
  have e : (\sum_(i<j) v^+j) = j%:R*v^+j.
    rewrite sumr_const card_ord.
    exact: esym (@mulr_natl R (v^+j) j).
  rewrite -e; apply: ler_sum=> i _.
  exact: (@ler_wiXn2l R v (ltW hv) (ltW h1) j i (ltnW (ltn_ord i))).
apply: le_trans (_ : (\sum_(i<k) (i.+1)%:R*(v*v)^+i.+1) <=
    C*(\sum_(i<k) v^+i.+1)) _.
- rewrite big_distrr /=; apply: ler_sum=> i _.
  rewrite exprMn mulrA.
  exact: (@ler_wpM2r R (v^+i.+1) (exprn_ge0 _ (ltW hv)) _ _ (hW i.+1)).
rewrite expr2.
exact: (@ler_wpM2l R C hC _ _ (giusti_jn_shifted_geometric k (ltW hv) h1)).
Qed.

Lemma giusti_jn_log_nat_power (v : R) k :
  0 < v -> RealExponential.logarithm (v^+k) = k%:R*RealExponential.logarithm v.
Proof.
move=> hv; elim: k=> [|k IH].
- by rewrite expr0 real_logarithm_one mul0r.
rewrite exprS real_logarithm_product ?exprn_gt0 // IH.
by rewrite -[in ((k.+1)%:R : R)]addn1 natrD mulrDl mul1r addrC.
Qed.
End PrefixBounds.

Section FactorBound.
Variable R : realType.
Variable q : R.
Hypothesis hq : 1 < q.
Variable n : nat.
Local Notation L := (@RealExponential.logarithm R).
Local Notation E := (@RealExponential.exponential R).
Local Notation A := (giusti_jn_product q n).
Local Notation w k := ((q^-1)^+k).

Lemma giusti_jn_product_log k :
  L (A k) =
  \sum_(j<k) w j.+1 * (j.+1%:R * L q + (n+j.+1*n.+1)%N%:R*L 2).
Proof.
have hq0 := lt_trans ltr01 hq.
have h2 : (0:R) < 2 by rewrite ltr0n.
elim: k=> [|k IH].
- by rewrite giusti_jn_product_zero real_logarithm_one big_ord0.
rewrite giusti_jn_product_step.
have hPos := @giusti_jn_product_positive R q hq n k.
have hBase := @giusti_jn_product_base_positive R q hq n k.+1.
have hFactor := real_power_strictly_positive (w k.+1) hBase.
rewrite (real_logarithm_product hPos hFactor) IH
  (@real_logarithm_power R _ _ hBase) big_ord_recr /=.
rewrite /giusti_jn_product_base real_logarithm_product ?exprn_gt0 //
  !giusti_jn_log_nat_power //.
Qed.

Theorem giusti_2_3_products_bounded :
  exists C : R, 0 < C /\ forall k, A k <= C.
Proof.
have hq0 := lt_trans ltr01 hq.
have h2 : (0:R) < 2 by rewrite ltr0n.
have h2' : (1:R) <= 2 by rewrite ler1n.
have hU0 : 0 < q^-1 by rewrite invr_gt0.
have hU1 : q^-1 < 1.
  rewrite -{1}invr1 ltf_pV2.
  - exact hq.
  - exact hq0.
  exact ltr01.
pose t := Num.sqrt q^-1.
have ht : 0 < t by rewrite /t sqrtr_gt0.
have hT : t*t = q^-1 by rewrite /t -expr2 sqr_sqrtr ?ltW.
have ht1 : t < 1.
  rewrite -(ltr_sqr (ltW ht) (@ler01 R)) expr1n expr2 hT.
  exact hU1.
have hLq : 0 <= L q.
  by rewrite -(@real_logarithm_one R) real_logarithm_order ?ltr01 ?ltW.
have hL2 : 0 <= L 2.
  by rewrite -(@real_logarithm_one R) real_logarithm_order ?ltr01.
pose a := n%:R*L 2.
pose b := L q+n.+1%:R*L 2.
have ha : 0 <= a by rewrite /a mulr_ge0 ?ler0n.
have hb : 0 <= b by rewrite /b addr_ge0 ?mulr_ge0 ?ler0n.
pose B := a*(1/(1-q^-1))+b*(1/(1-t))^+2.
exists (E B); split; first exact (real_exponential_positive (RealExponential.laws R) B).
move=> k.
have hG := @giusti_jn_shifted_geometric R q^-1 k (ltW hU0) hU1.
have hW := @giusti_jn_weighted_geometric R t k ht ht1.
rewrite hT in hW.
have e : L (A k) = a*(\sum_(i<k) w i.+1)+b*(\sum_(i<k) (i.+1)%:R*w i.+1).
  rewrite giusti_jn_product_log !big_distrr -big_split /=.
  apply: eq_bigr=> i _.
  rewrite /a /b natrD natrM.
  ring.
rewrite -(real_exponential_logarithm (RealExponential.laws R) (@giusti_jn_product_positive R q hq n k))
  real_exponential_order e /B.
exact: lerD (@ler_wpM2l R a ha _ _ hG) (@ler_wpM2l R b hb _ _ hW).
Qed.
End FactorBound.
