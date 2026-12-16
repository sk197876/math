(** OpenAI (2026), Section 5.3.
    The terms in the horizontal height test over a curved centre. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessGeometric.
Variable R : realType.

(** Source for [aer_excess_geometric_budget]: blueprint
    eq:lt:horizontal-height-error and eq:lt:normal-error.
    The quantities b and t are the two quadratic Gaussian weights.
    The term independent of the energy occurs only in t. *)
Definition aer_excess_geometric_budget (s g a e b t : R) :=
  g*a+s^+2*((b+t)*e+t).

Variables s g a e b t : R.
Local Notation U := (aer_excess_geometric_budget s g a e b t).
Hypotheses (sn : 0 <= s) (s1 : s <= 1) (gn : 0 <= g)
  (an : 0 <= a) (a1 : a <= s^+2) (en : 0 <= e) (gb : g <= b) (tn : 0 <= t).

(** Source for [aer_excess_budget_order]: blueprint
    eq:ex:multiplier-bounds. Each of the three contributions
    will be used separately. *)
Lemma aer_excess_budget_order :
    [ /\ 0 <= U, g*a <= U, s^+2*((b+t)*e) <= U,
      s^+2*(b*e) <= U & s^+2*t <= U ].
Proof.
have p := mulr_ge0 gn an.
have q := mulr_ge0 (sqr_ge0 s) (mulr_ge0 (le_trans gn gb) en).
have r := mulr_ge0 (sqr_ge0 s) (mulr_ge0 tn en).
have v := mulr_ge0 (sqr_ge0 s) tn.
rewrite /aer_excess_geometric_budget [(_+_)*e]mulrDl ![s^+2*(_+_)]mulrDr.
by split; lra.
Qed.

(** Source for [aer_excess_tilt_weight]: blueprint
    eq:lt:horizontal-height-error. The gradient of the multiplier
    pairs with the square root of the energy and the scaled
    length u of the displacement. *)
Lemma aer_excess_tilt_weight u v x :
    0 <= v -> v^+2 <= 4*a -> 0 <= x -> x^+2 <= e ->
    0 <= u -> g*(1+u^+2) <= b ->
    v*x*(s*u*g) <= 2*U.
Proof.
move=> vn sq xn bound un hi.
have [_ l1 _ l2 _] := aer_excess_budget_order.
have p := sqr_ge0 (v/2-x*(s*u)).
have q := ler_wpM2r (sqr_ge0 (s*u)) bound.
have le : v*x*(s*u) <= a+s^+2*(u^+2*e).
  by nra.
have step := ler_wpM2r en (le_trans
  (ler_wpM2l gn (ltac:(by rewrite lerDr) : u^+2 <= 1+u^+2)) hi).
have eqn : v*x*(s*u*g) = g*(v*x*(s*u)) by ring.
rewrite eqn; apply: (le_trans (ler_wpM2l gn le)).
have id : g*(a+s^+2*(u^+2*e)) = g*a+s^+2*((g*u^+2)*e) by ring.
rewrite id; have := le_trans (ler_wpM2l (sqr_ge0 s) step) l2.
lra.
Qed.

(** Source for [aer_excess_field_density]: blueprint
    eq:lt:horizontal-height-error. The derivative of the
    horizontal lift includes the error of the chart. *)
Lemma aer_excess_field_density (l d y D A H : R) :
    0 < l -> 0 <= d <= 1 -> 0 <= y -> y <= b -> 0 <= D -> D <= b+t ->
    A <= 2 * l*y -> H <= D+6*d*(y+D) ->
    H+l^-1*A <= 15*(b+t).
Proof.
move=> lp /andP[dn d1] yn yb dn0 dt size diff.
have pos : 0 <= l^-1 by rewrite invr_ge0 ltW.
have le := ler_wpM2l pos size.
rewrite [in leRHS]mulrA [l^-1*(2 * l)]mulrCA mulVf ?(gt_eqF lp) // mulr1 in le.
have small := ler_piMl (addr_ge0 yn dn0) d1.
rewrite -mulrA in diff.
by move: tn; lra.
Qed.

(** Source for [aer_excess_horizontal_value]: blueprint
    eq:lt:horizontal-height-error. The displacement is at most
    five times the radius of the patch. This avoids a factor
    depending on the scale in front of the moment. *)
Theorem aer_excess_horizontal_value (n : nat) (y D r h d B H j : R) :
    0 <= B -> 0 <= d <= B -> 0 <= y -> y <= b -> y <= 5*g ->
    0 <= D -> D <= b+t -> 0 <= j -> j <= e ->
    0 <= h -> h <= B -> H <= 15*(b+t) ->
    `|r| <= h*(e*H)+(n%:R*(2*d*y)+6*d*(y+D)*j) ->
    `|a*r| <= (27+10*n%:R)*B*U.
Proof.
move=> bn /andP[dn db] yn yb small dd dt jn je hn hb size err.
have [_ u1 u2 _ _] := aer_excess_budget_order.
have bt := addr_ge0 (le_trans gn gb) tn.
have ad := mulr_ge0 an bn.
have big := ler_wpM2l (mulr_ge0 an hn) (ler_wpM2l en size).
have main : a*(h*(e*H)) <= 15*B*U.
  rewrite mulrA.
  apply: (le_trans big).
  have le := ler_wpM2l (mulr_ge0 (ler0n R 15) bn) u2.
  have part := ler_wpM2r (mulr_ge0 bt en) (ler_pM an hn a1 hb).
  apply: (le_trans _ (le_trans (ler_wpM2l (ler0n R 15) part) _)).
  - by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
  apply: (le_trans _ le); by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
have first : a*(n%:R*(2*d*y)) <= 10*n%:R*B*U.
  have hi := ler_wpM2l (mulr_ge0 an (mulr_ge0 (ler0n R n) (ler0n R 2)))
    (ler_pM dn yn db small).
  have last := ler_wpM2l (mulr_ge0 (mulr_ge0 (ler0n R 10) (ler0n R n)) bn) u1.
  apply: (le_trans _ (le_trans hi _)).
  - by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
  apply: (le_trans _ last); by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
have last : a*(6*d*(y+D)*j) <= 12*B*U.
  have add : y+D <= 2*(b+t) by move: tn; lra.
  have head := ler_pM (mulr_ge0 an dn) (mulr_ge0 (addr_ge0 yn dd) jn)
    (ler_pM an dn a1 db) (ler_pM (addr_ge0 yn dd) jn add je).
  apply: (le_trans _ (le_trans (ler_wpM2l (ler0n R 6) head) _)).
  - by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
  apply: (le_trans _ (ler_wpM2l (mulr_ge0 (ler0n R 12) bn) u2)).
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
rewrite normrM (ger0_norm an).
apply: (le_trans (ler_wpM2l an err)).
rewrite [a*(_+_)]mulrDr [a*(_+_)]mulrDr.
apply: (le_trans (lerD main (lerD first last))).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End ExcessGeometric.
