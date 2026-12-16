(** OpenAI (2026), Lemma 5.3.
    Scale the constants of an inherited normal frame. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From OpenAI2026aer Require Import ScaledVariation NormalCoordinateFrame NormalErrorFactor.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.


Section ExcessChartCost.
Variable R : realType.

Local Lemma excess_max_scale (a b l c : R) :
    a * l <= c -> b * l <= c -> Num.max a b * l <= c.
Proof.
move=> al bl.
by case: (leP a b).
Qed.

Variables (m n : nat) (k C : R).
Local Notation c := (@aer_variation_constant R m k).
Local Notation frame := (@aer_normal_frame_constant R).
Local Notation J a := (@aer_normal_constant R m n a k).

(** Source for [aer_excess_frame_rate]: blueprint eq:st:gauge-bound.
    The original coordinates are bounded by four times p.
    The coefficient for the connection on the small ball
    therefore satisfies w² l = k² p. *)
Lemma aer_excess_frame_rate (p l : R) :
    0 <= k -> 0 < l -> l <= p ->
    exists w, [ /\ 0 <= w, k <= w, w^+2 * l = k^+2* p &
      frame w * l <= frame k * p ].
Proof.
move=> kn lp pl.
pose w := Num.sqrt (k^+2* p/l).
have pn := ltW (lt_le_trans lp pl).
have ln := ltW lp.
have wn : 0 <= w := sqrtr_ge0 _.
have eqn : w^+2 * l = k^+2* p.
  by rewrite /w sqr_sqrtr ?divr_ge0 ?mulr_ge0 ?sqr_ge0 // divfK ?gt_eqF.
have kw : k <= w.
  rewrite -(ler_sqr kn wn).
  by rewrite -(ler_pM2r lp) eqn ler_wpM2l // sqr_ge0.
exists w; split=> //.
rewrite /aer_normal_frame_constant -!mulrA; apply: (ler_wpM2l (ler0n R 2)).
apply: excess_max_scale.
- have le : w * l <= k* p.
    rewrite -(ler_sqr (mulr_ge0 wn ln) (mulr_ge0 kn pn)) !exprMn.
    rewrite [l^+2]expr2 mulrA eqn [p^+2]expr2 mulrA.
    exact (ler_wpM2l (mulr_ge0 (sqr_ge0 k) pn) pl).
  apply: (le_trans le); apply: (ler_wpM2r pn); by rewrite le_max lexx.
rewrite -[4*w^+2 * l]mulrA eqn mulrA.
by apply: (ler_wpM2r pn); rewrite le_max lexx orbT.
Qed.

Local Lemma excess_scaled_normal (b l g : R) :
    0 <= k -> 0 <= g -> l <= g -> b * l <= frame k * g -> J b * l <= J (frame k) * g.
Proof.
move=> kn gn lg bg.
rewrite /aer_normal_constant.
apply: excess_max_scale; first apply: excess_max_scale.
- rewrite mul1r.
  apply: (le_trans lg); apply: (ler_peMl gn); by rewrite !le_max lexx.
- have eqn : 2 * m%:R*b*k * l = (2 * m%:R*k)*(b * l) by ring.
  rewrite eqn.
  apply: (le_trans (ler_wpM2l (mulr_ge0 (mulr_ge0 (ler0n R 2) (ler0n R m)) kn) bg)).
  rewrite mulrA [2 * m%:R*k*frame k]mulrAC.
  by apply: (ler_wpM2r gn); rewrite !le_max lexx orbT.
rewrite -!mulrA.
apply: (le_trans (ler_wpM2l (sqrtr_ge0 _)
  (ler_wpM2l (sqrtr_ge0 _) (ler_wpM2l (ler0n R 2) bg)))).
rewrite !mulrA.
apply: (ler_wpM2r gn); rewrite !le_max.
by rewrite lexx orbT.
Qed.

(** Source for [aer_excess_chart_cost]: blueprint eq:st:gamma
    and eq:ex:moment-derivative. The constant does not
    depend on the ratio between the two chart radii. *)
Theorem aer_excess_chart_cost :
    0 <= k -> 1 <= C ->
    exists K : R, 1 <= K /\
    forall l p h r w, 0 < l -> l <= p -> 0 <= r <= h ->
      frame w * l <= frame k* p ->
    let d := C*(k*(4* p)) in
    let B := K*(p+h) in
    [ /\ 0 <= d <= B, c*(l+r) <= B, 8*frame w * l <= B,
      4*d+2*k*r <= B & J (frame w) * l <= B ].
Proof.
move=> kn c1.
pose D := C*k*4.
pose K := Num.max (Num.max c (8*frame k)) (Num.max (4*D+2*k) (J (frame k))).
have one : 1 <= K by rewrite /K !le_max lexx !orbT.
exists K; split=> // l p h r w lp pl /andP[rn rh] bound d B.
have pn := ltW (lt_le_trans lp pl).
have hn := le_trans rn rh.
have gn := addr_ge0 pn hn.
have pg : p <= p+h by rewrite lerDl.
have rg := le_trans rh (ltac:(by rewrite lerDr) : h <= p+h).
have cn : 0 <= c by rewrite /aer_variation_constant le_max (mulr_ge0 (ler0n R 4) kn).
have fn : 0 <= frame k by rewrite /aer_normal_frame_constant mulr_ge0 ?ler0n // le_max kn.
have fs := le_trans bound (ler_wpM2l fn pg).
have dn : 0 <= D := mulr_ge0 (mulr_ge0 (le_trans ler01 c1) kn) (ler0n R 4).
have eqn : d = D* p by rewrite /d /D; ring.
have db : d <= D*(p+h) by rewrite eqn; exact (ler_wpM2l dn pg).
have short : 4*d+2*k*r <= B.
  apply: (le_trans (lerD (ler_wpM2l (ler0n R 4) db)
    (ler_wpM2l (mulr_ge0 (ler0n R 2) kn) rg))).
  rewrite [4*(D*_)]mulrA -mulrDl.
  by apply: (ler_wpM2r gn); rewrite /K !le_max lexx !orbT.
have pos : 0 <= d by rewrite eqn; exact (mulr_ge0 dn pn).
split=> //.
- rewrite pos /=; apply: (le_trans _ short).
  have := mulr_ge0 kn rn; by lra.
- apply: (le_trans (ler_wpM2l cn (lerD pl rh))).
  by apply: (ler_wpM2r gn); rewrite /K le_max le_max lexx.
- rewrite -mulrA; apply: (le_trans (ler_wpM2l (ler0n R 8) fs)).
  rewrite mulrA; by apply: (ler_wpM2r gn); rewrite /K !le_max lexx orbT.
apply: (le_trans (excess_scaled_normal kn gn (le_trans pl pg) fs)).
apply: (ler_wpM2r gn); rewrite /K le_max; apply/orP; right.
by rewrite le_max lexx orbT.
Qed.
End ExcessChartCost.
