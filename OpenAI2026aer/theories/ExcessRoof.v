(** OpenAI (2026), Lemma 5.2.
    The maximum over a decreasing family of intervals. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ExcessMaximum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessRoof.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

(** Source for [aer_excess_future_maximum]: blueprint eq:ex:future.
    After removing the exponential factor, the competitors
    are one function and a constant endpoint term. *)
Definition aer_excess_future_maximum (F : R -> R) (c b t y : R) :=
  [ /\ c <= y,
    forall v, t <= v <= b -> F v <= y &
    y = c \/ exists v, t <= v <= b /\ y = F v ].

Local Notation top := aer_excess_future_maximum.

(** Source for [aer_excess_future_drop]: blueprint ex:envelope.
    If the maximum drops when the left endpoint moves from
    t to u, a maximiser lies between t and u. *)
Lemma aer_excess_future_drop (F : R -> R) (c b t u y z : R) :
    t <= u -> top F c b t y -> top F c b u z ->
    y = z \/ exists v, [/\ t <= v <= u, y = F v, z < y & F u <= z \/ b < u ].
Proof.
move=> tu [cy fy hit] [cz fz endp].
have zy : z <= y.
  case: endp=> [->|[v [/andP[uv vb] ->]]] //.
  exact (fy _ (introT andP (conj (le_trans tu uv) vb))).
case: (eqVneq y z)=> [->|ne]; first by left.
have lt : z < y by rewrite lt_neqAle eq_sym ne zy.
case: hit=> [eqn|[v [/andP[tv vb] eqn]]]; first by lra.
have vu : v < u.
  rewrite ltNge; apply/negP=> uv.
  have le := fz _ (introT andP (conj uv vb)); by lra.
right; exists v; split=> //.
- by rewrite tv (ltW vu).
case: (leP u b)=> ub; last by right.
by left; apply: fz; rewrite lexx.
Qed.

(** Source for [aer_excess_future_difference]: blueprint ex:envelope.
    On a short interval, the oscillation of the maximum
    is bounded by the oscillation of the original function. *)
Lemma aer_excess_future_difference (F : R -> R) (c b t u y z w e : R) :
    t <= u -> u <= b -> 0 < e -> top F c b t y -> top F c b u z ->
    (forall v, t <= v <= u -> `|w-F v| < e/2) ->
    `|y-z| < e.
Proof.
move=> tu ub ep ht hu near.
case: (aer_excess_future_drop tu ht hu)=> [->|[v [iv -> lt [le|bad]]]].
- by rewrite subrr normr0.
- have hv := near _ iv.
  have hi := near u (ltac:(by rewrite tu lexx)).
  rewrite ltr_norml in hv; rewrite ltr_norml in hi.
  have [vl vh] := andP hv; have [ul uh] := andP hi.
  by rewrite ltr_norml; apply/andP; split; lra.
by lra.
Qed.

Variables (F : line -> line) (a b c : R).
Local Notation clip t := (Num.max a (Num.min b t)).
Hypotheses (ab : a <= b)
  (cf : forall t, a <= t <= b -> {for t, continuous F}).

Local Lemma clipping (t u r : R) :
    a <= t <= b -> `|t-u| < r -> `|t-clip u| < r.
Proof.
move=> /andP[at0 tb].
rewrite !ltr_norml=> /andP[lo hi]; apply/andP.
move: ab=> le; case: (leP b u)=> bu.
- by rewrite max_r //; split; lra.
by case: (leP a u)=> au; split; lra.
Qed.

Local Lemma specification x : exists y, top F c b (clip x) y.
Proof.
have lo : a <= clip x by rewrite le_max lexx.
have hi : clip x <= b by rewrite ge_max ab ge_min lexx.
have [v [hv maxn]] := @aer_excess_maximum R (clip x) b F hi
  (fun t it => @cf _ (introT andP (conj (le_trans lo (andP it).1) (andP it).2))).
exists (Num.max c (F v)); split.
- by rewrite le_max lexx.
- by move=> t it; rewrite le_max (maxn _ it) orbT.
case: (leP (F v) c)=> le; first by left.
by right; exists v.
Qed.

(** Source for [aer_excess_future_exists]: blueprint eq:ex:future.
    The chosen function is constant outside the working interval
    and continuous at both endpoints as well as in its interior. *)
Theorem aer_excess_future_exists :
    exists H : line -> line, (forall t, a <= t <= b -> top F c b t (H t)) /\
      forall t, a <= t <= b -> {for t, continuous H}.
Proof.
have [H spec] := choice specification.
have at0 t (it : a <= t <= b) : top F c b t (H t).
  by have h := spec t; rewrite min_r ?(andP it).2 // max_r ?(andP it).1 in h.
exists H; split=> // t it U /nbhs_ballP[e ep inc].
have half : 0 < e/2 by rewrite divr_gt0 ?ltr0n.
have nb : nbhs (F t) (ball (F t) (e/2)) by apply/nbhs_ballP; exists (e/2).
have /nbhs_ballP[r rp close] := @cf _ it _ nb.
apply/nbhs_ballP; exists r=> // u hu; apply: inc.
change (is_true (`|H t-H u| < e)).
have small := clipping it hu.
have ub : clip u <= b by rewrite ge_max ab ge_min lexx.
case: (leP t (clip u))=> tu.
- apply: (@aer_excess_future_difference F c b t (clip u) (H t) (H u) (F t) e
    tu ub ep (at0 _ it) (spec u))=> v /andP[tv vu].
  apply: (close v); change (is_true (`|t-v| < r)).
  rewrite ltr_norml in small; move/andP: small=> [lo hi].
  by rewrite ltr_norml; apply/andP; split; lra.
rewrite distrC; apply: (@aer_excess_future_difference F c b (clip u) t (H u) (H t)
  (F t) e (ltW tu) (andP it).2 ep (spec u) (at0 _ it))=> v /andP[uv vt].
apply: (close v); change (is_true (`|t-v| < r)).
rewrite ltr_norml in small; move/andP: small=> [lo hi].
by rewrite ltr_norml; apply/andP; split; lra.
Qed.
End ExcessRoof.
