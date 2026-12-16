(** OpenAI (2026), Section 5.4. The radius and cost of coverage. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates NearHitRates ExcessAdjusted ExcessListPair.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessCoverTolerance.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).

(** Source for [aer_excess_cover_constants]: blueprint ex:barrier.
    Fix the same tolerance for the matching and the
    recovery of entries from the moment. *)
Lemma aer_excess_cover_constants (C P H : R) (q : nat) :
    0 < H -> exists h, [ /\ 0 < h, 3*C <= h & 8*P*q.+1%:R < H*(h/2)^+2 ].
Proof.
move=> hp.
pose x := 8*P*q.+1%:R.
pose d := Num.max 1 (Num.max (3*C) (x/H+1)).
have d1 : 1 <= d by rewrite /d le_max lexx.
have one : 3*C <= d by rewrite /d !le_max lexx !orbT.
have big : x/H+1 <= d by rewrite /d !le_max lexx !orbT.
have high : x < d*H by rewrite -ltr_pdivrMr //; lra.
exists (2*d); split; [by lra|by lra|].
have eqn : 2*d/2 = d by field.
rewrite eqn.
apply: (lt_le_trans high); rewrite mulrC [d^+2]expr2.
exact (ler_wpM2l (ltW hp) (ler_peMr (le_trans ler01 d1) d1)).
Qed.

Variables (T F a M l s C b h I : R).
Local Notation c := (C*Num.sqrt M).
Local Notation e := (C*(l*s)*Num.sqrt (M*E (-a))).
Local Notation r := (b*h*Num.sqrt I).
Hypotheses (tp : 0 < T) (logT : L T <= F/2) (fp : 256 <= F)
  (lo : F^+2 <= a) (hi : a <= T) (mn : 0 <= M) (lp : 0 < l)
  (sp : 0 < s) (cn : 0 <= C) (one : 1 <= b) (price : b <= T)
  (pos : 0 < h) (fit : h <= F) (big : 3*c <= h) (eqn : I = s^+2*E (-a)).

(** Source for [aer_excess_cover_tolerance]: blueprint ex:barrier
    and eq:ex:rough-height. The moment comparison uses the
    distance up to the clipping radius. *)
Theorem aer_excess_cover_tolerance :
    [ /\ e = l*(c*Num.sqrt I), e <= l*(r/2) & r/2 <= s ].
Proof.
have [first _ _ _ _] := @aer_excess_adjusted_room R T F a tp logT fp lo hi.
have same : e = l*(c*Num.sqrt I).
  by rewrite eqn; exact (@aer_excess_list_tolerance R l s C a sp M mn).
have rt := sqrtr_ge0 I.
have hp := le_trans fit (le_trans first hi).
have f4 := le_trans (ltac:(by rewrite ler_nat) : (4:R) <= 256) fp.
split; first exact same.
- rewrite same; apply: (ler_wpM2l (ltW lp)).
  have c0 := mulr_ge0 cn (sqrtr_ge0 M).
  have le := ler_peMl (ltW pos) one.
  rewrite [leRHS]mulrAC; apply: ler_wpM2r=> //; move: big; lra.
have sq : Num.sqrt (E (-a)) = E (-(a/2)).
  have id0 : E (-a) = E (-(a/2))^+2.
    by rewrite expr2 -(real_exponential_add laws); congr (E _); field.
  by rewrite id0 sqrtr_sqr (gtr0_norm (real_exponential_positive laws _)).
have le : b*h*Num.sqrt (E (-a)) <= 1.
  apply: (le_trans (ler_wpM2r (sqrtr_ge0 _)
    (ler_pM (le_trans ler01 one) (ltW pos) price hp))).
  rewrite sq -[T](real_exponential_logarithm laws tp)
    -!(real_exponential_add laws) -[leRHS](real_exponential_zero laws) real_exponential_order.
  have hi0 := ler_wpM2r (le_trans (ler0n R 4) f4) f4.
  by rewrite -expr2 in hi0; move: logT lo; lra.
rewrite eqn (@sqrtrM R _ _ (sqr_ge0 s)) sqrtr_sqr (gtr0_norm sp) [b*h*(s*_)]mulrCA [s*(b*h*_)]mulrA.
have step := ler_wpM2l (ltW sp) le.
rewrite mulr1 mulrA in step.
have nn : 0 <= (2:R)^-1 by rewrite invr_ge0 ler0n.
have low : (2:R)^-1 <= 1 by rewrite invf_le1 ?ltr0n ?ler1n.
exact (le_trans (ler_wpM2r nn step) (ler_piMr (ltW sp) low)).
Qed.
End ExcessCoverTolerance.
