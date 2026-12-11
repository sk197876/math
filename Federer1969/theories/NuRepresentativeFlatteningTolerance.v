(** Federer (1969), 4.2.26, p. 430. Quantify the choice of a
    near-identity Lipschitz bound in the approximation argument. *)
From mathcomp Require Import all_boot all_order all_algebra
  reals lra ring div.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [nu_near_identity_power_bound]: the powers of 1+e
    in the last display of Federer 4.2.26, p. 430, approach one
    with a linear error for e in [0,1]. *)
Lemma nu_near_identity_power_bound (R : realType) (e : R) k :
  0 <= e -> e <= 1 ->
  (1 + e) ^+ k <= 1 + (((2 : R) ^+ k) - 1) * e.
Proof.
move=> he he1; elim: k => [|k ih].
  by rewrite !expr0 subrr mul0r addr0.
have h2k : 1 <= (2 : R) ^+ k by rewrite exprn_ege1 // ler1n.
have hprod := ler_wpM2l (addr_ge0 ler01 he) ih.
rewrite !exprS; apply: le_trans hprod _.
have hcomp : 0 <= (((2 : R) ^+ k) - 1) * e * (1 - e).
  by rewrite !mulr_ge0 // !subr_ge0.
move: ((2 : R) ^+ k) hcomp => a.
by move=> hcomp; nra.
Qed.

(** Source for [nu_half_range_next_integer]: the distance from the
    representative bound nu/2 to the next integer is positive
    in Federer 4.2.26, p. 430. *)
Lemma nu_half_range_next_integer (R : realType) (nu : nat) :
  (nu%:R / 2 : R) < ((nu %/ 2).+1)%:R.
Proof.
pose q := (nu %/ 2)%N.
pose r := (nu %% 2)%N.
have e := congr1 (fun t : nat => (t%:R : R)) (divn_eq nu 2).
rewrite natrD natrM -/r -/q in e.
have hR : (r%:R : R) < 2 by rewrite ltr_nat /r ltn_mod.
change ((nu%:R / 2 : R) < q.+1%:R).
rewrite -(addn1 q) natrD.
have hTwo : (0 : R) < 2 by rewrite ltr0n.
rewrite -(ltr_pM2r hTwo) divfK ?gt_eqF //.
by rewrite e mulrDl mul1r ltrD2l.
Qed.

(** Source for [nu_flattening_tolerance]: for a positive proposed
    mass gap, choose e small enough for both the approximation
    bound and integer rounding in Federer 4.2.26, p. 430. *)
Lemma nu_flattening_tolerance (R : realType) m nu (a b : R) :
  0 <= b -> b < a ->
  exists e : R, [ /\ 0 < e, e <= 1,
    (((1 + e) ^+ m) ^+ 2) * (nu%:R / 2) < ((nu %/ 2).+1)%:R &
    ((1 + e) ^+ m) ^+ 2 * b +
      2 * ((1 + e) ^+ m) * (((1 + e) ^+ m) * e + e) < a ].
Proof.
move=> hb hGap.
pose c := (nu%:R / 2 : R).
pose q := (((nu %/ 2).+1)%:R : R).
pose p := (2 : R) ^+ m.
pose d := (2 : R) ^+ (2 * m)%N - 1.
pose k := d * b + 2 * p * (p + 1).
have hc : 0 <= c by rewrite /c divr_ge0 // ler0n.
have hq : c < q := nu_half_range_next_integer R nu.
have hp : 1 <= p by rewrite /p exprn_ege1 // ler1n.
have hd : 0 <= d by rewrite /d subr_ge0 exprn_ege1 // ler1n.
have hk : 0 <= k by rewrite /k addr_ge0 ?mulr_ge0 ?ler0n //; lra.
have hdc0 := mulr_ge0 hd hc.
have hDc : 0 < d * c + 1 by lra.
have hDk : 0 < k + 1 by lra.
pose r := (q-c) / (d*c+1).
pose s := (a-b) / (k+1).
have hr : 0 < r by rewrite /r divr_gt0 // subr_gt0.
have hs : 0 < s by rewrite /s divr_gt0 // subr_gt0.
pose t := Num.min 1 (Num.min r s).
have ht : 0 < t by rewrite /t !lt_min ltr01 hr hs.
pose e := t / 2.
have he : 0 < e by rewrite /e divr_gt0 ?ltr0n.
have het : e < t.
  rewrite /e ltr_pdivrMr ?ltr0n //.
  lra.
have he1 : e <= 1.
  apply: le_trans (ltW het) _.
  by rewrite /t ge_min lexx.
have hmin : t <= Num.min r s by rewrite /t ge_min lexx orbT.
have her : e < r.
  apply: lt_le_trans het (le_trans hmin _).
  by rewrite ge_min lexx.
have hes : e < s.
  apply: lt_le_trans het (le_trans hmin _).
  by rewrite ge_min lexx orbT.
have her' : e * (d*c+1) < q-c.
  by move: her; rewrite /r (ltr_pdivlMr _ _ hDc).
have hes' : e * (k+1) < a-b.
  by move: hes; rewrite /s (ltr_pdivlMr _ _ hDk).
pose x := (1 + e) ^+ m.
have hx : 0 <= x by rewrite /x exprn_ge0 ?addr_ge0 ?ltW.
have hxp : x <= p.
  rewrite /x /p; apply: lerXn2r.
  - by rewrite nnegrE addr_ge0 ?ltW.
  - by rewrite nnegrE ler0n.
  have eTwo : (1 + 1 : R) = 2 by lra.
  by rewrite -eTwo lerD2l.
have hx2 : x ^+ 2 <= 1 + d * e.
  rewrite /x -exprM mulnC.
  exact: nu_near_identity_power_bound (ltW he) he1.
exists e; split=> //.
- apply: le_lt_trans (ler_wpM2r hc hx2) _.
  by clear -her' he; nra.
have hb' := ler_wpM2r hb hx2.
have hxe := ler_wpM2r (ltW he) hxp.
have hUpper : 2 * x * (x * e + e) <= 2 * p * (p * e + e).
  apply: ler_pM.
  - by rewrite mulr_ge0 ?ler0n.
  - exact: (addr_ge0 (mulr_ge0 hx (ltW he)) (ltW he)).
  - by apply: ler_wpM2l; first rewrite ler0n.
  by rewrite lerD2r.
have hSum := lerD hb' hUpper.
apply: le_lt_trans hSum _.
rewrite /k in hes'.
by clear -hes' he; nra.
Qed.
