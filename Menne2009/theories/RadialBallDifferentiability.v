(** Menne (2009), proof of 2.5 by the variant of Allard's
    8.3, p. 256. The open-ball mass is nondecreasing. By
    Federer's monotone differentiation theorem it has a
    finite nonnegative derivative at almost every smaller
    radius. The truncation at the outer radius extends
    the finite mass profile to the real line. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology lra.
From Federer Require Import CoveringFamilyUP MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  RealCurveDerivativeUP MonotoneStieltjesDifferentiation LebesgueScalarMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OpenBallDifferentiability.
Variables (R : realType) (X : metricType R).
Variables (mu : set X -> \bar R) (a : X) (r : R).
Local Notation B := (metric_open_ball a).
Local Notation mass s := (fine (mu (B s))).
Local Notation capped := (fun s : R => mass (Num.min r s)).
Local Notation Leb := (@lebesgue_scalar_measure R).

Theorem menne2009_2_5_radial_mass_differentiable :
  is_measure mu -> mu (B r) \is a fin_num ->
  (forall s, s <= r -> mu (B s) \is a fin_num) /\
  (forall s, 0 <= capped s) /\
  (forall s t, s <= t -> capped s <= capped t) /\
  (forall t v, t < r -> has_real_curve_derivative capped t v <->
    has_real_curve_derivative (fun s => mass s) t v) /\
  measure_almost_everywhere Leb [set t | exists v, 0 <= v /\ has_real_curve_derivative capped t v].
Proof.
move=> measure_mu finite_r.
have mono s t : s <= t -> (mu (B s) <= mu (B t))%E.
  by move=> st; apply: (measure_mono measure_mu)=> x xs; exact: lt_le_trans xs st.
have finite s : s <= r -> mu (B s) \is a fin_num.
  move=> sr; rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)).
  apply: le_lt_trans (mono s r sr) _.
  by rewrite -(fineK finite_r) ltey.
have min_r s : Num.min r s <= r by rewrite ge_min lexx.
have positive s : 0 <= capped s.
  by rewrite -lee_fin (fineK (finite _ (min_r s))); exact: measure_nonnegative.
have capped_mono s t : s <= t -> capped s <= capped t.
  move=> st; rewrite -lee_fin !(fineK (finite _ (min_r _))).
  exact: mono _ _ (le_min2 (lexx r) st).
split; first exact: finite.
split; first exact: positive.
split; first exact: capped_mono.
split; last exact: monotone_real_derivative_exists_ae capped_mono.
  move=> t v tr.
  have local s : s < r -> capped s = mass s by move=> sr; rewrite minC min_l ?ltW.
  have quot h : `|h| < r-t ->
      (capped (t+h)-capped t)/h = (mass (t+h)-mass t)/h.
    move=> small; rewrite (local _ tr) (local (t+h)) //.
    have := le_lt_trans (ler_norm h) small; lra.
  split=> limit e e0; have [d [d0 close]] := limit e e0.
  all: exists (Num.min d (r-t)); split; first by rewrite lt_min d0 subr_gt0 tr.
  all: move=> h /andP [h0 hsmall]; move: hsmall; rewrite lt_min=> /andP [hd hr].
  all: have hh : 0 < `|h| < d by rewrite h0 hd.
  - rewrite -(quot h hr); exact: close h hh.
  - rewrite (quot h hr); exact: close h hh.
Qed.

End OpenBallDifferentiability.
