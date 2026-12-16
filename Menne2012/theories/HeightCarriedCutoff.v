(** Menne (2010), proof of Lemma 3.15(6), p. 396, and
    Menne (2012), proof of Lemma 5.7(8), p. 33. A height
    can be set to zero away from the set carrying its
    measure. Its measurability and all the norms in these
    statements are unchanged by this almost-everywhere step. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP MeasurableAlmostModification MeasureExponentAlmostEquality
  TotalScalarLpUP TotalScalarCutoff RealNormUP NormMetric.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightCarriedCutoff.
Variables (R : realType) (X : choiceType).
Variables (mu : set X -> \bar R) (F : set X) (f : X -> R).
Local Notation meas h := (@is_measure_measurable_function R X
  [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)] mu (total_scalar_function h)).
Local Notation g := (total_scalar_cutoff F f).

Theorem menne_height_carried_cutoff :
  is_measure mu -> measure_almost_everywhere mu F -> meas f ->
  (forall x, F x -> 0 <= f x) ->
  meas g /\ (forall x, 0 <= g x) /\
  forall p : \bar R, (1 <= p)%E -> total_scalar_lp_norm mu p f = total_scalar_lp_norm mu p g.
Proof.
move=> measure_mu carried f_meas f0.
have cut_equal : measure_almost_equal mu (total_scalar_function f) (total_scalar_function g).
  apply: (measure_almost_everywhere_mono measure_mu _ carried)=> x Fx.
  exists (f x); split; first by [].
  change (g x = f x); exact: (@total_scalar_cutoff_on R X F f x Fx).
have g_meas := measurable_function_almost_equal measure_mu f_meas cut_equal.
split; first exact: g_meas.
split.
  move=> x; case: (pselect (F x))=> yes.
  - by rewrite (@total_scalar_cutoff_on R X F f x yes); exact: f0.
  - by rewrite (@total_scalar_cutoff_off R X F f x yes).
exact: (@measure_exponent_norm_almost_equal R X mu measure_mu _ _ f_meas g_meas cut_equal).
Qed.

End HeightCarriedCutoff.
