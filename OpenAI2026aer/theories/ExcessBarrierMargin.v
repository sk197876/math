(** OpenAI (2026), Proposition 5.4. The comparison at a possible failure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import RadialDifferentiation InwardBarrier ExcessSupport
  ContactPotential GaussianDifferentiation ExcessComparison ExcessCrossing.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessBarrierMargin.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).
Variables (a b : R) (F I : line -> line).
Local Notation path := (fun t => a <= t <= b).
Hypotheses (ab : a <= b)
  (cf : forall t, path t -> {for t, continuous F})
  (ci : forall t, path t -> {for t, continuous I})
  (ip : forall t, path t -> 0 < I t)
  (initial : 0 <= F a).

Local Lemma excess_margin_end :
    F b < 0 -> exists v, path v /\ F v < 0 /\
      forall u, a <= u <= v -> -I u <= F u.
Proof.
move=> fail.
case: (pselect (forall u, path u -> -I u <= F u))=> good.
- by exists b; rewrite lexx andbT.
move/existsNP: good=> [r /not_implyP[hr bad]].
have ar := (andP hr).1.
have high : -F a-I a < 0.
  have := @ip a (introT andP (conj (lexx _) ab)); move: initial; lra.
have low : 0 <= -F r-I r.
  have : F r < -I r by rewrite ltNge; apply/negP.
  lra.
pose G := fun t : line => (-F t-I t : line).
have cg u (hu : a <= u <= r) : {for u, continuous G}.
  have pu := introT andP (conj (andP hu).1 (le_trans (andP hu).2 (andP hr).2)).
  apply: cvgB; last exact (@ci _ pu).
  exact (cvgN (@cf _ pu)).
have [v [/andP[av vr] same before]] := aer_excess_first_crossing ar cg high low.
have pv := introT andP (conj (ltW av) (le_trans vr (andP hr).2)).
have := @ip _ pv; rewrite /G in same=> iv.
exists v; split=> //; split; first by lra.
move=> u /andP[au uv]; case: (eqVneq u v)=> [->|ne]; first by lra.
have strict : u < v by rewrite lt_neqAle uv ne.
by have := before _ (introT andP (conj au strict)); rewrite /G; lra.
Qed.

(** Source for [aer_excess_barrier_margin]: blueprint
    eq:ex:barrier-derivative and eq:ex:comparison.
    Stop before F is less than minus I. If there is a
    negative value, take the last zero before it. The
    lower support has a positive forward secant there. *)
Theorem aer_excess_barrier_margin :
    (forall t, a <= t < b -> F t = 0 ->
      (forall u, a <= u <= t -> -I u <= F u) ->
      exists (g : R -> R) (d r : R),
        [ /\ 0 < d, 0 < r, diff g t d, g t = F t &
          forall u, t < u <= b -> u-t < r -> g u <= F u ]) ->
    0 <= F b.
Proof.
move=> slope; rewrite leNgt; apply/negP=> fail.
have [v [hv [fv good]]] := excess_margin_end fail.
have [av vb] := andP hv.
pose G := fun t : line => (-F t : line).
have cg u (hu : a <= u <= v) : {for u, continuous G}.
  exact (cvgN (@cf _ (introT andP (conj (andP hu).1 (le_trans (andP hu).2 vb))))).
have left : G a <= 0 by rewrite /G oppr_le0.
have right : 0 < G v by rewrite /G oppr_gt0.
have [t [/andP[at0 tv] eqn last]] := aer_excess_last_crossing av cg left right.
have it := introT andP (conj at0 (lt_le_trans tv vb)).
have zero : F t = 0 by rewrite /G in eqn; lra.
have [g [d [r [dp rp dg same step]]]] := slope _ it zero
  (fun u hu => good _ (introT andP (conj (andP hu).1 (le_trans (andP hu).2 (ltW tv))))).
have [s [sp bound]] := dg d dp.
pose x := Num.min r (Num.min s (v-t)).
have xp : 0 < x by rewrite /x !lt_min rp sp subr_gt0 tv.
pose h := x/2.
have hp : 0 < h by rewrite /h; lra.
have hs : h < x by rewrite /h; lra.
rewrite /x !lt_min in hs; move/andP: hs=> [hr /andP[hs hb]].
have sec := bound h (ltac:(by rewrite (gtr0_norm hp) hp hs)).
rewrite ltr_norml in sec; move/andP: sec=> [positive _].
have more : 0 < (g (t+h)-g t)/h by lra.
rewrite ltr_pdivlMr // mul0r same zero in more.
have hit : t < t+h <= v by apply/andP; split; lra.
have end0 : t < t+h <= b by apply/andP; split; lra.
have neg := last _ hit; rewrite /G in neg.
have le := step _ end0 (ltac:(by rewrite [t+h]addrC addrK)).
lra.
Qed.
End ExcessBarrierMargin.
