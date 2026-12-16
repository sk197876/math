(** OpenAI (2026), Lemma 4.1. On a bounded rectangle
    the translates of a function with quadratic decay have
    a common summable majorant. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground TopologicalProductMaps
  RealCurveDerivativeUP RealCurveDerivativeLaws RealDerivativeContinuity
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives
  ScalarAbsoluteValueCurve FlatPolynomialPositiveDifferential
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound.
From OpenAI2026aer Require Import ContactSeries.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Tail.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

(** Source for [aer_contact_decay]: blueprint ct:new-periodised.
    Each positive compact scale interval has its own constant. *)
Definition aer_contact_decay (k : R -> R -> R) :=
  forall d L : R, 0 < d -> d <= L ->
    exists b, 0 < b /\ forall x s, d <= s <= L -> s <= `|x| ->
      `|k x s| * x^+2 <= b.

(** Source for [aer_contact_box]: blueprint ct:new-periodised.
    Rectangles centred at the origin exhaust the plane. *)
Definition aer_contact_box (L : R) : set (line * line) :=
  [set p | `|p.1| <= L /\ `|p.2| <= L].

(** Source for [aer_contact_floor]: blueprint ct:new-periodised.
    The lower scale bound leaves the whole region s ≥ a
    and a neighbourhood of it unchanged. *)
Definition aer_contact_floor (a t : R) := Num.max (a/2) t.

(** Source for [aer_contact_partial]: blueprint ct:new-periodised.
    Use the terms indexed by the integers from −n to n. *)
Definition aer_contact_partial (a l : R) (k : R -> R -> R) (n : nat)
    (p : line * line) : line :=
  let s := aer_contact_floor a p.2 in
  k p.1 s + \sum_(i < n)
    (k (p.1 + i.+1%:R * l) s + k (p.1 - i.+1%:R * l) s).

(** Source for [aer_contact_partial_step]: blueprint ct:new-periodised.
    The two new terms occur at opposite ends of the interval. *)
Lemma aer_contact_partial_step a l k n (p : line * line) :
    aer_contact_partial a l k n.+1 p - aer_contact_partial a l k n p =
      k (p.1 + n.+1%:R * l) (aer_contact_floor a p.2) +
      k (p.1 - n.+1%:R * l) (aer_contact_floor a p.2).
Proof.
rewrite /aer_contact_partial big_ord_recr /=; ring.
Qed.

Local Lemma reciprocal_identity (x b l : R) :
    0 < x -> 0 < l ->
    (8*b/l^+2 / x - 8*b/l^+2 / (x+1)) * (x * l / 2)^+2 =
      b * (2 * x / (x+1)).
Proof.
move=> xp lp.
have y : 0 < x + 1 by lra.
have z : 0 < l^+2 := exprn_gt0 2 lp.
by field; rewrite ?(gt_eqF xp) ?(gt_eqF y) ?(gt_eqF z) ?(gt_eqF lp).
Qed.

Local Lemma reciprocal_bound (n : nat) (l b d : R) :
    0 < l -> 0 < b -> 0 <= d -> d * (n.+1%:R * l / 2)^+2 <= b ->
    d <= 8 * b / l^+2 / n.+1%:R - 8 * b / l^+2 / n.+2%:R.
Proof.
move=> lp bp _ le.
pose N := (n.+1%:R : R).
have np : 0 < N by rewrite /N ltr0n.
have np1 : 0 < N + 1 by lra.
have hp : 0 < N * l / 2 by rewrite divr_gt0 ?mulr_gt0.
have eq := @reciprocal_identity N b l np lp.
rewrite -[n.+2%:R]natr1 -(ler_pM2r (exprn_gt0 2 hp)) eq.
apply: le_trans le _; rewrite -[b in b <= _]mulr1.
apply: (ler_wpM2l (ltW bp)).
rewrite ler_pdivlMr // mul1r.
have one : 1 <= N by rewrite /N ler1n.
by lra.
Qed.

(** Source for [aer_contact_pair_bound]: blueprint ct:new-periodised.
    At all sufficiently large indices the distance of each
    translate from zero is at least half the translation length. *)
Lemma aer_contact_pair_bound (k : R -> R -> R) (d L l b : R) :
    0 < l -> 0 < b ->
    (forall x s, d <= s <= L -> s <= `|x| -> `|k x s| * x^+2 <= b) ->
    forall (n : nat) x s, 2*L <= n.+1%:R * l -> `|x| <= L -> d <= s <= L ->
      `|k (x + n.+1%:R * l) s + k (x - n.+1%:R * l) s| <=
        16 * b / l^+2 / n.+1%:R - 16 * b / l^+2 / n.+2%:R.
Proof.
move=> lp bp bound n x s large hx hs.
pose h := n.+1%:R * l.
have hp : 0 < h by rewrite /h mulr_gt0 ?ltr0n.
have hh : L <= h/2 by rewrite /h; lra.
have term y : h/2 <= `|y| ->
    `|k y s| <= 8 * b / l^+2 / n.+1%:R - 8 * b / l^+2 / n.+2%:R.
  move=> hy.
  have le := bound y s hs (le_trans (andP hs).2 (le_trans hh hy)).
  apply: (@reciprocal_bound n l b _ lp bp (normr_ge0 _)).
  have cmp := lerXn2r 2 (ltW (divr_gt0 hp (ltr0n R 2))) (normr_ge0 y) hy.
  rewrite -normrX (ger0_norm (sqr_ge0 y)) in cmp.
  exact (le_trans (ler_wpM2l (normr_ge0 _) cmp) le).
rewrite ler_norml in hx; have [lo hi] := andP hx.
have left : h/2 <= `|x+h|.
  by apply: le_trans _ (ler_norm _); lra.
have right : h/2 <= `|x-h|.
  by rewrite distrC; apply: le_trans _ (ler_norm _); lra.
apply: le_trans (ler_normD _ _) _.
apply: le_trans (lerD (term _ left) (term _ right)) _.
rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_contact_partial_tail]: blueprint ct:new-periodised.
    This is the summable bound for the symmetric series. *)
Theorem aer_contact_partial_tail (a l L : R) (k : R -> R -> R) :
    0 < a -> 0 < l -> a <= L -> aer_contact_decay k ->
    aer_contact_tail (aer_contact_partial a l k) (aer_contact_box L).
Proof.
move=> ap lp al decay.
have p : 0 < a/2 by rewrite divr_gt0.
have h : a/2 <= L by lra.
have [b [bp bound]] := decay _ _ p h.
pose N := Num.Def.archi_bound (2*L/l).
have lp' := lt_le_trans ap al.
have bn : 2*L/l < N%:R := archi_boundP
  (ltW (divr_gt0 (mulr_gt0 (ltr0n R 2) lp') lp)).
exists (16*b/l^+2), N; split.
- by rewrite divr_gt0 ?exprn_gt0 ?mulr_gt0 ?ltr0n.
- move=> n hn [x t] [/= hx ht].
  have large : 2*L <= n.+1%:R * l.
    rewrite -ler_pdivrMr //.
    apply: le_trans (ltW bn) _; by rewrite ler_nat; exact (leq_trans hn (leqnSn n)).
  have range : a/2 <= aer_contact_floor a t <= L.
    by rewrite /aer_contact_floor le_max lexx ge_max h (le_trans (ler_norm t) ht).
  rewrite aer_contact_partial_step /=.
  exact (@aer_contact_pair_bound k _ _ _ _ lp bp bound n x _ large hx range).
Qed.
End Tail.
