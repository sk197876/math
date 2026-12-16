(** OpenAI (2026), Lemma 4.1. The derivative of the integral
    in the scale variable and its converse. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve CurveArcLength
  StieltjesIntegral StieltjesMonotone LebesgueContinuousDegenerateIntegral
  RealSegmentIntegralDifference SummableRealFunctionUP MeasureSubsetIntegral
  LebesgueScalarMeasure.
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

(** Source for [aer_contact_primitive_derivative]: blueprint ct:contact.
    The integral over [0,s] has derivative f(s) for s positive.
    The proof bounds a secant between the lower and upper values
    on the intervening segment. *)
Lemma aer_contact_primitive_derivative (f : line -> line) (s : R) :
    continuous f -> 0 < s -> D (fun t => I 0 t f) s (f s).
Proof.
move=> cf sp e ep.
have half : 0 < e / 2 by rewrite divr_gt0.
have nb : nbhs (f s) (ball (f s) (e/2)) by apply/nbhs_ballP; exists (e/2).
have /nbhs_ballP[d dp close] := cf s _ nb.
exists (Num.min d s); split; first by rewrite lt_min dp sp.
move=> h /andP[hp]; rewrite lt_min=> /andP[hd hs].
pose l := f s - e/2.
pose u := f s + e/2.
have ord a b : 0 <= a -> a <= b ->
    (forall t, a <= t <= b -> `|t-s| <= `|h|) ->
    l * (b-a) <= I 0 b f - I 0 a f <= u * (b-a).
  move=> ap ab sub.
  rewrite -(@aer_contact_integral_cat R 0 a b f ap ab cf)
    [I 0 a f + _]addrC addrK.
  apply: (@aer_contact_integral_order R a b l u f ab cf)=> t ht.
  have near : `|s-t| < d by rewrite distrC; exact: le_lt_trans (sub t ht) hd.
  have nearf : `|f s-f t| < e/2 := close t near.
  rewrite ltr_norml in nearf; have [lo hi] := andP nearf.
  rewrite /u /l; by apply/andP; split; lra.
have step : l <= (I 0 (s+h) f - I 0 s f) / h <= u.
  case: (ltP 0 h)=> pos.
  - have h1 := ord s (s+h) (ltW sp) (ltac:(by lra))
      (ltac:(move=> t /andP[st th]; rewrite ler_norml (gtr0_norm pos);
        by apply/andP; split; lra)).
    rewrite [s+h-s]addrAC subrr add0r in h1.
    by rewrite ler_pdivlMr // ler_pdivrMr.
  - rewrite (ler0_norm pos) in hp hs.
    have h1 := ord (s+h) s (ltac:(by lra)) (ltac:(by lra))
      (ltac:(move=> t /andP[th ts]; rewrite ler_norml (ler0_norm pos);
        by apply/andP; split; lra)).
    have eq : s - (s+h) = -h by ring.
    have sym : (I 0 (s+h) f - I 0 s f) / h =
        (I 0 s f - I 0 (s+h) f) / -h.
      by rewrite invrN -[I 0 s f - _]opprB mulrNN.
    rewrite eq in h1.
    by rewrite sym ler_pdivlMr // ler_pdivrMr.
have [lo hi] := andP step; rewrite /l in lo; rewrite /u in hi.
rewrite ltr_norml; by apply/andP; split; lra.
Qed.

(** Source for [aer_contact_primitive_value]: blueprint ct:contact.
    The antiderivative and the variable-endpoint integral have
    equal increments. *)
Lemma aer_contact_primitive_value (f : line -> line) (F : R -> R) (a b : R) :
    0 < a -> a <= b -> continuous f ->
    (forall s, a <= s <= b -> D F s (f s)) ->
    I a b f = F b - F a.
Proof.
move=> ap ab cf diff.
pose g t := F t - I 0 t f.
have zero s : a <= s <= b -> D g s 0.
  move=> hs; have sp := lt_le_trans ap (andP hs).1.
  have h := has_real_curve_derivative_subtract (diff s hs)
    (@aer_contact_primitive_derivative f s cf sp).
  by rewrite subrr in h.
have lo := @aer_lower_slope R g a b 0 ab
  (fun t ht => ex_intro _ 0 (conj (zero t ht) (lexx _))).
have hi := @aer_upper_slope R g a b 0 ab
  (fun t ht => ex_intro _ 0 (conj (zero t ht) (lexx _))).
have cat := @aer_contact_integral_cat R 0 a b f (ltW ap) ab cf.
rewrite /g mul0r in lo hi; by lra.
Qed.
End Interval.
