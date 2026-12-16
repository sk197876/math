(** Menne (2010), proof of Lemma 3.15(6), inequality (II), p. 396,
    and Menne (2012), proof of Lemma 5.7(8), p. 33. Split the norm
    along the covering sets by zero-extending the same height on
    each of them and applying the Lebesgue norm triangle inequality. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralUniqueness MeasureNullModification MeasurableFunctionUP RestrictedFunctionMeasurability
  CountablyMeasurableUP MeasurableTotalCutoff TotalScalarCutoff
  TotalScalarLpUP TotalScalarLpNormLaws TotalScalarMeasurability FunctionLatticeUP
  RestrictedTotalLone RealPower RealNormUP NormMetric MeasureLpNorm.
From Menne2010 Require Import HeightLayerNorm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightLayerRestrictions.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis measure_mu : is_measure mu.
Variables (f : X -> R) (p : R).
Local Notation meas g := (@is_measure_measurable_function R X
  [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)]
  mu (total_scalar_function g)).
Hypotheses (measurable_f : meas f)
  (sign_f : forall x, 0 <= f x) (p1 : 1 <= p).
Local Notation Lp mu g := (total_scalar_lp_norm mu p%:E g).
Local Notation cut S := (total_scalar_cutoff S f).

Local Lemma height_cutoff_measurable S :
  measure_measurable mu S ->
  meas (cut S).
Proof.
move=> meas_S.
have piecewise : cut S = (fun x => if pselect (S x) then f x else 0).
  apply: funext=> x; case: pselect=> hx.
  - exact: (@total_scalar_cutoff_on R X S f x hx).
  - exact: (@total_scalar_cutoff_off R X S f x hx).
rewrite piecewise.
exact (@measurable_total_cutoff R X (real_norm_metric_space (scalar_absolute_value_norm R))
  mu measure_mu S f 0 meas_S measurable_f).
Qed.

Local Lemma height_cutoff_sign S x : 0 <= cut S x.
Proof.
by have [yes|no] := pselect (S x); [rewrite (@total_scalar_cutoff_on R X S f x yes) | rewrite (@total_scalar_cutoff_off R X S f x no)].
Qed.

Lemma menne_height_restricted_norm S :
  measure_measurable mu S ->
  Lp (measure_restrict mu S) f = Lp mu (cut S).
Proof.
move=> meas_S.
have measure_S := measure_restrict_is_measure measure_mu S.
have f_S := measurable_function_for_restricted_measure measure_mu S measurable_f.
have [a [integral norm_a]] := @menne_nonnegative_height_norm_integral R X (measure_restrict mu S) f p
  measure_S p1 f_S sign_f.
have total := (@restricted_real_integral_cutoff_iff R X mu measure_mu S
  (fun x => real_power (f x) p) a meas_S).1 integral.
have power_cut : total_scalar_cutoff S (fun x => real_power (f x) p) =
    (fun x => real_power (cut S x) p).
  apply: funext=> x; case: (pselect (S x))=> yes.
  - by rewrite !(@total_scalar_cutoff_on R X S _ x yes).
  - by rewrite !(@total_scalar_cutoff_off R X S _ x yes) real_power_zero_base ?gt_eqF //;
      exact: lt_le_trans ltr01 p1.
rewrite power_cut in total.
have [b [cut_integral norm_b]] := @menne_nonnegative_height_norm_integral R X mu (cut S) p
  measure_mu p1 (height_cutoff_measurable meas_S) (height_cutoff_sign S).
have same := measure_integral_unique total cut_integral.
by change (measure_lp_norm (measure_restrict mu S) (fun u : R => `|u|) p (total_scalar_function f) =
  measure_lp_norm mu (fun u : R => `|u|) p (total_scalar_function (cut S))); rewrite norm_a norm_b same.
Qed.

Theorem menne_height_restricted_cover_norm (A B C : set X) :
  measure_countably_measurable mu setT ->
  measure_measurable mu A -> measure_measurable mu B -> measure_measurable mu C ->
  measure_almost_everywhere_on mu A (B `|` C) ->
  (Lp (measure_restrict mu A) f <= Lp (measure_restrict mu B) f + Lp (measure_restrict mu C) f)%E.
Proof.
move=> count_mu meas_A meas_B meas_C cover.
rewrite !menne_height_restricted_norm //.
pose g x := cut B x+cut C x.
have g0 x : 0 <= g x := addr_ge0 (height_cutoff_sign B x) (height_cutoff_sign C x).
have meas_g : meas g.
  exact: (function_lattice_add (total_scalar_measurable_lattice measure_mu)
    (height_cutoff_measurable meas_B) (height_cutoff_measurable meas_C)).
have compare := @menne_height_norm_of_superlevels R X X mu mu (cut A) g p 1 1
  measure_mu measure_mu count_mu count_mu (height_cutoff_measurable meas_A) meas_g
  (height_cutoff_sign A) g0 p1 ltr01 ltr01.
have compare_sets t : 0 < t ->
    (mu [set x | (t < cut A x)%R] <= 1 * mu [set x | (t < 1*g x)%R])%E.
  move=> t0; rewrite mul1e.
  pose S := [set x | t < cut A x].
  pose N := A `\` (B `|` C).
  have except : mu N = 0%E := cover.
  have mass : mu S = mu (S `\` N).
    apply: (@measure_null_modification_value R X mu measure_mu S (S `\` N) N except).
    by move=> x outside; split=> [hx|[hx _]].
  rewrite mass; apply: (measure_mono measure_mu)=> x [above_t outside].
  change (is_true (t < 1*g x)); rewrite mul1r.
  change (is_true (t < cut A x)) in above_t.
  have Ax : A x.
    by apply: contrapT=> off; move: above_t; rewrite total_scalar_cutoff_off // ltNge ltW.
  have in_cover : (B `|` C) x by apply: contrapT=> none; apply: outside; split.
  rewrite (@total_scalar_cutoff_on R X A f x Ax) in above_t.
  apply: (lt_le_trans above_t).
  case: in_cover=> in_piece; rewrite /g.
  - by rewrite (@total_scalar_cutoff_on R X B f x in_piece) lerDl; exact: height_cutoff_sign.
  - by rewrite (@total_scalar_cutoff_on R X C f x in_piece) lerDr; exact: height_cutoff_sign.
have h := compare compare_sets.
rewrite real_power_one_base mulr1 mul1e in h.
apply: le_trans h _.
exact: (@total_scalar_lp_norm_triangle R X mu measure_mu p%:E (cut B) (cut C)
  (ltac:(by rewrite lee_fin)) (height_cutoff_measurable meas_B) (height_cutoff_measurable meas_C)).
Qed.

End HeightLayerRestrictions.
