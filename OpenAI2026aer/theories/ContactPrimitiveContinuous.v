(** OpenAI (2026), Lemma 4.1. Continuous dependence of
    scale integrals on the integrand and the upper endpoint. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve CurveArcLength
  StieltjesIntegral StieltjesMonotone LebesgueContinuousDegenerateIntegral
  RealSegmentIntegralDifference SummableRealFunctionUP MeasureSubsetIntegral
  LebesgueScalarMeasure ContinuousSegmentBound CompactSectionUniform
  TopologicalProductMaps.
From OpenAI2026aer Require Import InwardCalculus ContactAction ContactInterval.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section Interval.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Local Notation I := (@aer_contact_integral R).

(** Source for [aer_contact_integral_move]: blueprint ct:contact.
    Changing the upper endpoint changes the integral by at
    most the length of the extra interval times a bound on f. *)
Lemma aer_contact_integral_move (f : line -> line) (a b L M : R) :
    continuous f -> 0 <= a <= L -> 0 <= b <= L -> 0 <= M ->
    (forall t, 0 <= t <= L -> `|f t| <= M) ->
    `|I 0 a f - I 0 b f| <= `|a-b| * M.
Proof.
move=> cf ha hb mp bound.
have inc x y : 0 <= x -> x <= y -> y <= L ->
    `|I 0 y f - I 0 x f| <= `|y-x| * M.
  move=> xp xy yl.
  rewrite -(@aer_contact_integral_cat R 0 x y f xp xy cf)
    [I 0 x f + _]addrC addrK [`|y-x|]ger0_norm ?subr_ge0 //.
  apply: (@aer_contact_action_bound R line `[x,y] _ _
    (@aer_contact_interval_action R x y xy) f M cf mp).
  move=> t; rewrite /= in_itv /= => /andP[xt ty].
  by apply: bound; rewrite (le_trans xp xt) (le_trans ty yl).
case: (leP b a)=> ba.
- exact: inc b a (andP hb).1 ba (andP ha).2.
- rewrite distrC [`|a-b|]distrC.
  exact: inc a b (andP ha).1 (ltW ba) (andP hb).2.
Qed.

Local Lemma floor_change (s t : R) :
    `|Num.max 0 s - Num.max 0 t| <= `|s-t|.
Proof.
rewrite ler_norml; have h : -`|s-t| <= s-t <= `|s-t| by rewrite -ler_norml.
have [lo hi] := andP h; have p := normr_ge0 (s-t).
rewrite !maxEle; case: (leP 0 s)=> hs; case: (leP 0 t)=> ht;
  by apply/andP; split; lra.
Qed.

Variable X : topologicalType.

(** Source for [aer_contact_primitive_continuous]: blueprint ct:contact.
    A continuous integrand gives a jointly continuous primitive.
    Negative upper endpoints are replaced by zero. *)
Theorem aer_contact_primitive_continuous (f : line * X -> line) :
    continuous f ->
    continuous (fun p : X * line =>
      (I 0 (Num.max 0 p.2) (fun v => f (v,p.1)) : line)).
Proof.
move=> cf [x s] U /nbhs_ballP[e ep ballU].
pose F y v := f (v,y).
have cF y : continuous (F y) := @aer_contact_fibre R line X f y cf.
pose h (t : R) := Num.max 0 t.
have h0 t : 0 <= h t by rewrite /h le_max lexx.
pose L := h s + 1.
have sp := h0 s.
have lp : 0 < L by rewrite /L; lra.
have hs : 0 <= h s <= L by rewrite /L sp; lra.
have [M [mp bound]] := @continuous_positive_segment_bound R (F x) 0 L (cF x).
have half : 0 < e / 2 by rewrite divr_gt0.
have [q [qp small]] := @aer_contact_tolerance R line `[0,L] (I 0 L) (L-0)
  (@aer_contact_interval_action R 0 L (ltW lp)) _ half.
rewrite subr0 in small.
have [V [op [vx close]]] := @compact_sections_locally_uniform R line X
  f `[0,L] x q cf (@segment_compact R 0 L) qp.
pose d := Num.min 1 (e/2/M).
have dp : 0 < d by rewrite /d lt_min ltr01 divr_gt0.
have n1 : nbhs (x,s) [set p | V p.1].
  exact: (@first_projection_continuous X line (x,s) V
    (open_nbhs_nbhs (conj op vx))).
have n2 : nbhs (x,s) [set p | `|s-p.2| < d].
  apply: (@second_projection_continuous X line (x,s) (ball s d)).
  by apply/nbhs_ballP; exists d.
apply: filterS (filterI n1 n2)=> [[y t] [vy st]].
have close' : `|h s - h t| < d := le_lt_trans (floor_change s t) st.
rewrite /d lt_min in close'; have [one little] := andP close'.
have ht : 0 <= h t <= L.
  rewrite h0 /L /=; rewrite ltr_norml in one; have := (andP one).1; by lra.
have move : `|I 0 (h s) (F x) - I 0 (h t) (F x)| < e/2.
  apply: le_lt_trans (@aer_contact_integral_move (F x) _ _ _ _
    (cF x) hs ht (ltW mp) bound) _.
  by rewrite -ltr_pdivlMr.
have vary : `|I 0 (h t) (F x) - I 0 (h t) (F y)| < e/2.
  rewrite distrC; apply: le_lt_trans _ small.
  apply: le_trans _ (ler_wpM2r (ltW qp) (andP ht).2).
  have hact := @aer_contact_interval_action R 0 (h t) (h0 t).
  rewrite subr0 in hact.
  apply: (@aer_contact_action_diff_bound R line _ _ _ hact _ _ q
    (cF y) (cF x) (ltW qp)).
  move=> v; rewrite /= in_itv /= => /andP[vp vt].
  apply: ltW; apply: close vy _.
  by rewrite /= in_itv /= vp (le_trans vt (andP ht).2).
apply: ballU.
change (is_true (`|I 0 (h s) (F x) - I 0 (h t) (F y)| < e)).
apply: le_lt_trans (ler_distD (I 0 (h t) (F x)) _ _) _.
by have h' := ltrD move vary; lra.
Qed.
End Interval.
