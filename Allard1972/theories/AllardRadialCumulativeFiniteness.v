(** Allard (1972), proof of 5.1(1), pp. 444–445.
    The radius measures vanish on the negative
    half-line. Consequently each closed lower ray
    has the mass of its compact nonnegative part,
    and its cumulative value is a real number. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import RealMetricBackground IntervalBumpFunctions
  MeasureUP MeasureBasic RadonMeasureUP MeasurePushforward MeasureNullModification MeasureAlmostBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialCumulativeFiniteness.
Variable R : realType.
Local Notation S := (real_line_metric R).

Lemma allard_radius_image_negative_null (X : choiceType) (rho : set X -> \bar R) (u : X -> S) :
  is_measure rho -> (forall x, 0 <= u x) ->
  measure_pushforward u rho [set t : S | t < 0] = 0%E.
Proof.
move=> measure_rho u_nonnegative; rewrite /measure_pushforward.
have -> : u @^-1` [set t : S | t < 0] = set0.
  apply/seteqP; split=> x; last by [].
  by move=> h; move: (lt_le_trans h (u_nonnegative x)); rewrite ltxx.
exact: measure_empty measure_rho.
Qed.

Theorem allard_radial_cumulative_finite (beta : set S -> \bar R) :
  is_measure beta -> is_radon_measure beta -> beta [set x : S | x < 0] = 0%E ->
  forall t : R,
    beta [set x : S | x <= t] = (fine (beta [set x : S | x <= t]))%:E /\
    (t < 0 -> fine (beta [set x : S | x <= t]) = 0).
Proof.
move=> measure_beta radon_beta negative_null t.
pose lower := [set x : S | x <= t].
case: (lerP 0 t)=> nonnegative_t.
- pose segment : set S := [set x : S | (0 <= x) && (x <= t)].
  have lower_eq : beta lower = beta segment.
    apply: (@measure_null_modification_value R S beta measure_beta lower segment
      [set x : S | x < 0] negative_null).
    move=> x hx; have x0 : 0 <= x by rewrite leNgt; exact/negP.
    by rewrite /lower /segment /= x0.
  have finite : beta lower \is a fin_num.
    rewrite lower_eq (ge0_fin_numE (measure_nonnegative measure_beta segment)).
    exact: (@radon_compact_finite R S beta radon_beta segment (@segment_compact R 0 t)).
  split; first exact: esym (fineK finite).
  by [].
- have zero : beta lower = 0%E.
    exact: (@measure_null_subset R S beta measure_beta lower [set x : S | x < 0]
      (fun x hx => le_lt_trans hx nonnegative_t) negative_null).
  by rewrite /lower in zero; rewrite zero fine0.
Qed.

End RadialCumulativeFiniteness.
