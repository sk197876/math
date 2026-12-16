(** OpenAI (2026), Lemma 4.1. The derivative tests at
    a maximum on a truncated continuation set. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import InwardCalculus.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section ContactCurves.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).

(** Source for [aer_contact_left]: blueprint ct:new-maximum.
    At a maximum relative to a left neighbourhood the
    two-sided derivative is nonnegative. *)
Lemma aer_contact_left (f : R -> R) x d (r : R) :
    0 < r -> D f x d ->
    (forall h, 0 < h < r -> f (x-h) <= f x) -> 0 <= d.
Proof.
move=> rp df maxf; rewrite leNgt; apply/negP=> dn.
have [b [bp close]] := df (-d) (ltac:(by rewrite oppr_gt0)).
pose h := Num.min r b / 2.
have m : 0 < Num.min r b by rewrite lt_min rp bp.
have mr : Num.min r b <= r by rewrite ge_min lexx.
have mb : Num.min r b <= b by rewrite ge_min lexx orbT.
have hp : 0 < h by rewrite /h; lra.
have hr : 0 < h < r by apply/andP; split=> //; rewrite /h; lra.
have hb : 0 < `|-h| < b by rewrite normrN (gtr0_norm hp) hp /h; lra.
have slope := close (-h) hb.
have pos : 0 <= (f (x-h) - f x) / -h.
  rewrite invrN mulrN oppr_ge0.
  apply: mulr_le0_ge0; first by rewrite subr_le0 maxf.
  by rewrite invr_ge0 ltW.
have := le_lt_trans (ler_norm _) slope; by lra.
Qed.

(** Source for [aer_contact_right]: blueprint ct:contact.
    At a maximum relative to a right neighbourhood the
    two-sided derivative is nonpositive. *)
Lemma aer_contact_right (f : R -> R) x d (r : R) :
    0 < r -> D f x d ->
    (forall h, 0 < h < r -> f (x+h) <= f x) -> d <= 0.
Proof.
move=> rp df maxf; rewrite leNgt; apply/negP=> dp.
have [b [bp close]] := df d dp.
pose h := Num.min r b / 2.
have m : 0 < Num.min r b by rewrite lt_min rp bp.
have mr : Num.min r b <= r by rewrite ge_min lexx.
have mb : Num.min r b <= b by rewrite ge_min lexx orbT.
have hp : 0 < h by rewrite /h; lra.
have hr : 0 < h < r by apply/andP; split=> //; rewrite /h; lra.
have hb : 0 < `|h| < b by rewrite (gtr0_norm hp) hp /h; lra.
have slope := close h hb; rewrite ltr_norml in slope.
have pos : 0 < (f (x+h)-f x) / h by have := (andP slope).1; lra.
by move: pos; rewrite ltr_pdivlMr // mul0r subr_gt0 ltNge maxf.
Qed.

(** Source for [aer_contact_second]: blueprint ct:new-maximum.
    At a local maximum the second derivative is nonpositive.
    A positive second derivative would force a positive first
    derivative just to the right of the maximum. *)
Lemma aer_contact_second (f g : R -> R) x d (r : R) :
    0 < r -> (forall t, D f t (g t)) -> D g x d ->
    (forall h, `|h| < r -> f (x+h) <= f x) -> d <= 0.
Proof.
move=> rp df dg maxf; rewrite leNgt; apply/negP=> dp.
have gx : 0 <= g x.
  apply: (@aer_contact_left f x _ r rp (df x))=> h /andP[hp hr].
  exact: maxf (-h) (ltac:(by rewrite normrN (gtr0_norm hp))).
have [b [bp close]] := dg d dp.
have up h : 0 < h < b -> 0 < g (x+h).
  move=> /andP[hp hb].
  have small : 0 < `|h| < b by rewrite (gtr0_norm hp) hp hb.
  have slope := close h small; rewrite ltr_norml in slope.
  have pos : 0 < (g (x+h)-g x) / h by have := (andP slope).1; lra.
  by rewrite ltr_pdivlMr // mul0r subr_gt0 in pos; exact: le_lt_trans gx pos.
pose h := Num.min r b / 3.
have m : 0 < Num.min r b by rewrite lt_min rp bp.
have mr : Num.min r b <= r by rewrite ge_min lexx.
have mb : Num.min r b <= b by rewrite ge_min lexx orbT.
have hp : 0 < h by rewrite /h; lra.
have hb : 0 < h < b by apply/andP; split=> //; rewrite /h; lra.
have bound : f x <= f (x+h).
  rewrite -subr_ge0 -(mul0r (x+h-x)).
  apply: (@aer_lower_slope R f x (x+h) 0 (ltac:(by lra)))=> t /andP[xt th].
  exists (g t); split; first exact: df.
  case: (eqVneq x t)=> [<-|ne]; first exact gx.
  have hs : 0 < t-x < b.
    rewrite subr_gt0 (lt_neqAle x t) ne xt /=; have := (andP hb).2; by lra.
  by have h' := up _ hs; rewrite addrC subrK in h'; exact: ltW h'.
have nonpos : g (x+h) <= 0.
  apply: (@aer_contact_right f (x+h) _ h hp (df _))=> t /andP[tp th].
  rewrite -addrA; apply: le_trans _ bound; apply: maxf.
  rewrite ger0_norm ?addr_ge0 ?ltW //; rewrite /h in th *; by lra.
by rewrite leNgt (up _ hb) in nonpos.
Qed.
End ContactCurves.
