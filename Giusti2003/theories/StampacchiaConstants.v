(** Giusti (2003), Theorem 2.14, (2.51), p. 68.
    Combining the two interpolation steps gives the stated exponents
    of the original strong and BMO endpoint constants. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import RealPower RealPowerSuccessor.
From Giusti2003 Require Import MarcinkiewiczNormConstants.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section Constants.
Variable R : realType.

Lemma giusti_2_14_endpoint_exponents (s p q : R) :
  1 < s -> s < p -> p < q ->
  let theta := giusti_2_13_left_exponent s p q in
  let eta := giusti_2_13_right_exponent s p q in
  theta + (s/q)*eta = s/p /\ ((q-s)/q)*eta = (p-s)/p.
Proof.
move=> hs hsp hpq theta eta.
have [hT [hE [hSum hInv]]] := @giusti_2_13_norm_exponents R s p q hs hsp hpq.
have hs0 : 0 < s := lt_trans ltr01 hs.
have hq0 : 0 < q := lt_trans (lt_trans hs0 hsp) hpq.
have h := congr1 (fun t => s*t) hInv.
have hLeft : theta + (s/q)*eta = s/p.
  rewrite mulrDr in h.
  have e : s*(theta/s) = theta*(s/s) by ring.
  rewrite e divff ?lt0r_neq0 // mulr1 in h.
  have e' : s*(eta/q) = (s/q)*eta by ring.
  by rewrite e' in h.
split=> //.
have hGap := congr1 (fun t => t-s/p) hSum.
have e1 : theta+eta-s/p = ((q-s)/q)*eta.
  rewrite -hLeft.
  have -> : theta+eta-(theta+(s/q)*eta) = (1-s/q)*eta by ring.
  have eqQ : (q-s)/q = 1-s/q by rewrite mulrBl (divff (lt0r_neq0 hq0)).
  by rewrite eqQ.
rewrite e1 in hGap.
have hp0 : 0 < p := lt_trans hs0 hsp.
have eqP : (p-s)/p = 1-s/p by rewrite mulrBl (divff (lt0r_neq0 hp0)).
by rewrite eqP.
Qed.

Theorem giusti_2_14_endpoint_constants (s p q As Ainf B : R) :
  1 < s -> s < p -> p < q -> 0 < As -> 0 < Ainf -> 0 <= B ->
  let theta := giusti_2_13_left_exponent s p q in
  let eta := giusti_2_13_right_exponent s p q in
  real_power As theta * real_power (B * real_power As (s/q) * real_power Ainf ((q-s)/q)) eta =
  real_power B eta * real_power As (s/p) * real_power Ainf ((p-s)/p).
Proof.
move=> hs hsp hpq hAs hAinf hB theta eta.
have [hL hR] := @giusti_2_14_endpoint_exponents s p q hs hsp hpq.
have [hT [hE _]] := @giusti_2_13_norm_exponents R s p q hs hsp hpq.
have hs0 := lt_trans ltr01 hs.
have hq0 := lt_trans (lt_trans hs0 hsp) hpq.
have hS : 0 < s/q := divr_gt0 hs0 hq0.
have hI : 0 < (q-s)/q by rewrite divr_gt0 // subr_gt0; exact: lt_trans hsp hpq.
rewrite !real_power_product ?real_power_nonnegative ?mulr_ge0 //.
rewrite (@real_power_positive_iterate R As _ eta (ltW hAs) hS hE)
  (@real_power_positive_iterate R Ainf _ eta (ltW hAinf) hI hE).
rewrite hR.
have hFactor : real_power As theta *
    (real_power B eta * real_power As ((s/q)*eta) * real_power Ainf ((p-s)/p)) =
    (real_power B eta * real_power Ainf ((p-s)/p)) *
    (real_power As theta * real_power As ((s/q)*eta)) by ring.
rewrite hFactor -(@real_power_add_exponents_positive R As theta _ hAs) hL.
- ring.
exact: real_power_nonnegative.
Qed.
End Constants.
