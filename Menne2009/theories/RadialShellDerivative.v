(** Menne (2009), proof of 2.5 by the variant of Allard 8.3, p. 256.
    The shell term in Allard 4.10(1) is bounded by the mass of the
    open radial shell. Its right limit at the negative radial level
    is bounded by the ordinary derivative of the open ball mass. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import CoveringFamilyUP MeasureUP MeasureBasic
  FiniteMeasureSetDifference RealCurveDerivativeUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialShell.
Variables (R : realType) (X : metricType R).
Variable a : X.
Variable mu : set X -> \bar R.
Hypothesis measure_mu : is_measure mu.
Local Notation B := (metric_open_ball a).
Local Notation F := (fun t => fine (mu (B t))).
Local Notation shell r h := [set x : X | (r-h < mdist a x) && (mdist a x < r)].

Theorem menne2009_2_5_radial_shell_derivative (r v d ell : R) (I : R -> R) :
  0 < d -> (forall h, 0 < h < d -> measure_measurable mu (B (r-h))) ->
  (forall h, 0 < h < d -> mu (B (r-h)) \is a fin_num) ->
  mu (B r) \is a fin_num ->
  has_real_curve_derivative F r v ->
  (forall h, 0 < h < d -> ((I h)%:E <= mu (shell r h))%E) ->
  (forall e, 0 < e -> exists k, 0 < k /\ forall h, 0 < h < k -> `|I h/h-ell| < e) ->
  ell <= v.
Proof.
move=> d0 meas_finite finite_before finite_at derivative layer limit.
have compare h : 0 < h < d -> I h/h <= (F r-F (r-h))/h.
  move=> hr.
  have nested : B (r-h) `<=` B r.
    move=> x hx.
    have h0 := (andP hr).1.
    have shr : r-h < r by rewrite ltrBlDr ltrDl.
    exact: lt_trans hx shr.
  have diff := @finite_measure_nested_difference R X mu measure_mu (B (r-h)) (B r)
    (F (r-h)) (F r) (meas_finite h hr) nested (esym (fineK (finite_before h hr)))
    (esym (fineK finite_at)).
  have shell_sub : shell r h `<=` B r `\` B (r-h).
    move=> x /andP [gt lt]; split; first exact: lt.
    by move=> hx; move: (lt_trans hx gt); rewrite ltxx.
  have mass := le_trans (layer h hr) (measure_mono measure_mu shell_sub).
  rewrite diff lee_fin in mass.
  by apply: ler_wpM2r; [rewrite invr_ge0; exact: ltW (andP hr).1 |].
apply: contrapT=> /negP; rewrite -ltNge=> too_large.
pose e := (ell-v)/3.
have e0 : 0 < e by rewrite /e divr_gt0 ?subr_gt0 ?ltr0n.
have [delta [delta0 near_diff]] := derivative e e0.
have [k [k0 near_I]] := limit e e0.
pose h := Num.min d (Num.min delta k) / 2.
have hd0 : 0 < Num.min d (Num.min delta k) by rewrite !lt_min d0 delta0 k0.
have h0 : 0 < h by rewrite /h divr_gt0 ?ltr0n.
have h_small : h < Num.min d (Num.min delta k).
  by rewrite /h ltr_pdivrMr ?ltr0n //; lra.
have /andP [hd /andP [h_delta h_k]] : (h < d) && ((h < delta) && (h < k)).
  by move: h_small; rewrite !lt_min.
have hr : 0 < h < d by rewrite h0 hd.
have hc := compare h hr.
have hi := near_I h (ltac:(by rewrite h0 h_k)).
have h_abs : 0 < `|-h| < delta by rewrite normrN ger0_norm ?ltW // h0 h_delta.
have hs := near_diff (-h) h_abs.
change (is_true (`|(F (r + -h)-F r)/(-h)-v| < e)) in hs.
rewrite invrN mulrN -opprB -mulNr in hs.
have /andP [hi_low _] := (ltac:(by move: hi; rewrite ltr_norml) :
  -e < I h/h-ell < e).
have hs_high := ltr_normlW hs.
rewrite /e in hi_low hs_high.
lra.
Qed.

(** The boundary contribution has either sign. Applying the same
    shell comparison to its two signed versions bounds its absolute
    value by the derivative of the ball mass. *)
Corollary menne2009_2_5_radial_shell_absolute (r v d ell : R) (I : R -> R) :
  0 < d -> (forall h, 0 < h < d -> measure_measurable mu (B (r-h))) ->
  (forall h, 0 < h < d -> mu (B (r-h)) \is a fin_num) ->
  mu (B r) \is a fin_num ->
  has_real_curve_derivative F r v ->
  (forall h, 0 < h < d -> ((`|I h|)%:E <= mu (shell r h))%E) ->
  (forall e, 0 < e -> exists k, 0 < k /\ forall h, 0 < h < k -> `|I h/h-ell| < e) ->
  `|ell| <= v.
Proof.
move=> d0 measurable finite_before finite_at derivative layer limit.
have positive_part : ell <= v.
  apply: (@menne2009_2_5_radial_shell_derivative r v d ell I d0 measurable
    finite_before finite_at derivative _ limit)=> h hr.
  by apply: le_trans (layer h hr); rewrite lee_fin ler_norm.
have negative_part : -ell <= v.
  apply: (@menne2009_2_5_radial_shell_derivative r v d (-ell) (fun h => -I h) d0 measurable
    finite_before finite_at derivative).
  - move=> h hr; apply: le_trans (layer h hr).
    by move: (ler_norm (-I h)); rewrite normrN lee_fin.
  - move=> e e0; have [k [k0 near]] := limit e e0.
    exists k; split=> // h hr.
    have opposite : (-I h)/h - -ell = -(I h/h-ell) by ring.
    by rewrite opposite normrN; exact: near h hr.
by apply/ler_normlP; split=> //; rewrite lerN2.
Qed.

End RadialShell.
