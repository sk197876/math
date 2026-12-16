(** OpenAI (2026), Section 5.4. The margin between two groups of wells. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates NearHitRates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessSeparationPrice.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Variables (a b b0 d C h q p u : R).
Local Notation big := (E (d*b)).
Local Notation S := (big* p*u).
Local Notation gain := ((a^+20)^-1).
Local Notation Z := (a^+9*E (6*b0)).
Local Notation r := (32*Z*u).
Local Notation tol := (p*h*u).
Local Notation g := (8*C*a^+9*u).
Local Notation B := (640*q+2*(h+8*C)+32).
Hypotheses (a1 : 1 <= a) (b1 : 1 <= b) (log0 : L a <= b)
  (bn : 0 <= b0) (cap : b0 <= b)
  (cn : 0 <= C) (hn : 0 <= h) (qn : 0 <= q)
  (p1 : 1 <= p) (up : 0 < u) (price : 36+B <= d).

Local Lemma excess_separation_reserve :
    B*Z < gain*big.
Proof.
have ap := lt_le_trans ltr01 a1.
have nn : 0 <= B by move: qn hn cn; lra.
have step : B < E B by have := real_exponential_tangent laws B; lra.
rewrite mulrC [gain*big]mulrC ltr_pdivlMr ?exprn_gt0 //.
rewrite [Z*B]mulrC -mulrA -[Z*a^+20]mulrA.
have strict : B*(a^+9*(E (6*b0)*a^+20)) < E B*(a^+9*(E (6*b0)*a^+20)).
  by rewrite (ltr_pM2r (mulr_gt0 (exprn_gt0 9 ap)
    (mulr_gt0 (real_exponential_positive laws _) (exprn_gt0 20 ap)))).
apply: (lt_le_trans strict).
rewrite -[in leLHS](real_exponential_logarithm laws ap)
  -!real_exponential_natural_multiple -!(real_exponential_add laws)
  real_exponential_order.
have a0 := ler_peMr nn b1.
have edge := ler_wpM2r (le_trans ler01 b1) price.
by rewrite mulrDl in edge; move: log0 cap b1; lra.
Qed.

(** Source for [aer_excess_separation_price]: blueprint eq:ex:transition.
    The same lower bound on the gap both forces the split
    of the list and pays for the differential error away
    from the far region. *)
Theorem aer_excess_separation_price :
    2*(q*(10*r))+2*(tol+g) < S /\ r+(tol+g) <= gain*S.
Proof.
have ap := lt_le_trans ltr01 a1.
have pp := lt_le_trans ltr01 p1.
have exp1 : 1 <= E (6*b0).
  by rewrite -{1}(real_exponential_zero laws) real_exponential_order;
    exact (mulr_ge0 (ler0n R 6) bn).
have aa := exprn_ege1 9 a1.
have az := ler_peMr (le_trans ler01 aa) exp1.
have first := le_trans aa az.
have zn := le_trans ler01 first.
have fac := ler_peMr zn p1.
have extra : p <= Z* p := ler_peMl (ltW pp) first.
have common := le_trans az fac.
have r0 := ler_wpM2r (ltW up) (ler_wpM2l (ler0n R 32) fac).
have q0 := ler_wpM2l qn (ler_wpM2l (ler0n R 10) r0).
have h0 := ler_wpM2r (ltW up) (ler_wpM2r hn extra).
have g0 := ler_wpM2r (ltW up)
  (ler_wpM2l (mulr_ge0 (ler0n R 8) cn) common).
have fee : tol+g <= (h+8*C)*(Z* p)*u.
  apply: (le_trans (lerD h0 g0)).
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
have stop : B*(Z* p)*u < gain*S.
  by rewrite [B*(Z* p)]mulrA [gain*S]mulrA [gain*(big* p)]mulrA
    (ltr_pM2r up) (ltr_pM2r pp); exact excess_separation_reserve.
have non := mulr_ge0 (mulr_ge0 (addr_ge0 hn (mulr_ge0 (ler0n R 8) cn))
  (mulr_ge0 zn (ltW pp))) (ltW up).
have other := mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 640) qn)
  (mulr_ge0 zn (ltW pp))) (ltW up).
have rn := mulr_ge0 (mulr_ge0 (ler0n R 32) (mulr_ge0 zn (ltW pp))) (ltW up).
have short : gain <= 1 by rewrite invf_le1 ?exprn_gt0 //; exact (exprn_ege1 _ a1).
have sn : 0 <= S := mulr_ge0 (mulr_ge0 (ltW (real_exponential_positive laws _)) (ltW pp)) (ltW up).
have short0 : gain*S <= S := ler_piMl sn short.
split.
- apply: (le_lt_trans _ (lt_le_trans stop short0)).
  apply: (le_trans (lerD (ler_wpM2l (ler0n R 2) q0) (ler_wpM2l (ler0n R 2) fee))).
  have eqn : B*(Z* p)*u =
      2*(q*(10*(32*(Z* p)*u)))+2*((h+8*C)*(Z* p)*u)+32*(Z* p)*u by ring.
  by rewrite eqn lerDl.
apply: (le_trans _ (ltW stop)); apply: (le_trans (lerD r0 fee)).
have eqn : B*(Z* p)*u =
    32*(Z* p)*u+(h+8*C)*(Z* p)*u+(640*q*(Z* p)*u+(h+8*C)*(Z* p)*u) by ring.
by rewrite eqn lerDl; exact (addr_ge0 other non).
Qed.
End ExcessSeparationPrice.
