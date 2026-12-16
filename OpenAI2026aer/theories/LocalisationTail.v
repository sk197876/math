(** OpenAI (2026), Lemma 4.2. Choice of the scale in the
    estimate for the terms outside the Lipschitz neighbourhood. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section LocalisationTail.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

(** Source for [aer_localisation_exponential]: blueprint
    eq:ct:localized-source. The factor u in addition to the volume
    factor u^n bounds the reciprocal of eta. *)
Lemma aer_localisation_exponential n (A D u t e : R) :
  0 <= A -> 1 <= u -> 1 <= t -> t <= u -> 0 < e -> e^-1 <= u ->
  forall h : R, (4*A + `|D| + n.+1%:R)*u <= h ->
  A * u^+n * E (D*t - h) <= e/4.
Proof.
move=> ap u1 t1 tu ep inv h large.
have up : 0 <= u by lra.
have first : 0 <= 4*A by nra.
have step : 4*A <= E (4*A).
  have := real_exponential_tangent laws (4*A); lra.
have vu : u <= E u by have := real_exponential_tangent laws u; lra.
have power := lerXn2r n.+1 up (ltW (real_exponential_positive laws u)) vu.
have coeff := ler_pM first (exprn_ge0 _ up) step power.
have expo := ltW (real_exponential_positive laws (D*t - h)).
have est := ler_wpM2r expo coeff.
rewrite -real_exponential_natural_multiple -(real_exponential_add laws)
  -(real_exponential_add laws) in est.
have le : 4*A*u^+n.+1 * E (D*t-h) <= 1.
  apply: le_trans est _.
  rewrite -[leRHS](real_exponential_zero laws) real_exponential_order.
  have ad := ler_norm D.
  have nd := normr_ge0 D.
  by nra.
have bound := ler_wpM2r (mulr_ge0 (mulr_ge0 ap (exprn_ge0 n up)) expo) inv.
have rearr : u * (A * u^+n * E (D*t-h)) = 4*A*u^+n.+1 * E (D*t-h) / 4.
  rewrite exprS; by field.
rewrite rearr in bound.
have fin : e^-1 * (A * u^+n * E (D*t-h)) <= 1/4 by lra.
rewrite mulrC ler_pdivrMr // in fin.
by rewrite [leRHS]mulrC in fin; rewrite mulrA mulr1 in fin.
Qed.
(** Source for [aer_localisation_radius]: blueprint ct:localization.
    The ratio of the period to the given radius is at least k.
    With u = r/s, the restriction on the scale gives c eta^2 u
    at least T^2. The quadratic exponent in the tail then bounds
    all the linear exponents simultaneously. *)
Theorem aer_localisation_radius n (A D b k : R) :
  0 <= A -> 0 < b -> 0 < k ->
  exists c : R, 0 < c /\ forall r l s t e : R,
    0 < r -> k*r <= l -> 1 <= t -> 0 < e -> e <= 1 ->
    0 < s -> s <= c * e^+2 * r / t^+2 ->
    [ /\ s <= r, 2*s <= l &
      A * (r/s)^+n * E (D*t - (b*e*(r/s))^+2/4) <= e/4 ].
Proof.
move=> ap bp kp.
pose M := 4*A + `|D| + n.+1%:R.
have mp : 0 < M.
  have nn := normr_ge0 D.
  have np : (0:R) < n.+1%:R by rewrite ltr0n.
  rewrite /M; lra.
pose c := Num.min (Num.min 1 (k/2)) (b^+2/4 / M).
have cp : 0 < c.
  by rewrite /c !lt_min ltr01 !divr_gt0 ?exprn_gt0 ?ltr0n.
have c1 : c <= 1 by rewrite /c !ge_min lexx.
have ck : c <= k/2 by rewrite /c !ge_min lexx orbT.
have cb : c*M <= b^+2/4.
  have : c <= b^+2/4 / M by rewrite /c !ge_min lexx orbT.
  by rewrite ler_pdivlMr.
exists c; split=> // r l s t e rp kr t1 ep e1 sp small.
pose u := r/s.
have up : 0 < u by rewrite /u divr_gt0.
have tp : 0 < t by lra.
have st : s*t^+2 <= c*e^+2*r by move: small; rewrite ler_pdivlMr ?exprn_gt0.
have t2 : 1 <= t^+2 := exprn_ege1 2 t1.
have e2 : e^+2 <= 1 by nra.
have ce := ler_wpM2l (ltW cp) e2.
rewrite mulr1 in ce.
have er := ler_wpM2r (ltW rp) ce.
have sc : s <= c*r by nra.
split; [by nra | by nra | ].
have ru : t^+2 <= c*e^+2*u.
  by rewrite /u [c*e^+2*(r/s)]mulrA ler_pdivlMr // [t^+2*s]mulrC.
have tu : t <= u.
  have temp := ler_wpM2r (ltW up) (le_trans ce c1).
  rewrite mul1r in temp.
  by apply: (le_trans _ (le_trans ru temp)); nra.
have u1 := le_trans t1 tu.
have inv : e^-1 <= u.
  rewrite -[e^-1]mul1r ler_pdivrMr //.
  have low : c*e^+2 <= e.
    have := ler_wpM2r (sqr_ge0 e) c1; nra.
  rewrite mulrC; exact (le_trans (le_trans t2 ru) (ler_wpM2r (ltW up) low)).
apply: (@aer_localisation_exponential n A D u t e ap u1 t1 tu ep inv).
have mon := ler_wpM2r (mulr_ge0 (sqr_ge0 e) (ltW up)) cb.
have lg := ler_wpM2l (ltW mp) (le_trans t2 ru).
have mid : M <= b^+2/4*(e^+2*u).
  rewrite mulr1 in lg.
  apply: le_trans mon.
  have eqn : c*M*(e^+2*u) = M*(c*e^+2*u) by ring.
  by rewrite eqn.
have bound := ler_wpM2r (ltW up) mid.
rewrite /M in bound.
have eqn : b^+2/4*(e^+2*u)*u = (b*e*u)^+2/4 by field.
by rewrite eqn in bound.
Qed.
End LocalisationTail.
