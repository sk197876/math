(** Giusti (2003), section 10.4, application of Theorem 2.14.
    The open and closed ball give the same restricted Lebesgue
    measure. The Dirichlet solution and the Campanato comparisons
    can therefore use their respective natural carriers. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  EuclideanBallShellNull CoveringFamilyUP MetricClosedBalls TopologicalBorel BorelRegularMeasureUP
  MeasureUP MeasureRestriction MeasureAlmostBasic.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StampacchiaClosedBallRestriction.
Variables (R : realType) (m : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Variable (a : E) (r : R).
Hypothesis hr : 0 < r.
Local Notation B := (metric_open_ball a r).
Local Notation C := (metric_closed_ball a r).

Theorem giusti_10_63_closed_ball_restricted_measure :
  measure_restrict Leb C = measure_restrict Leb B.
Proof.
have hB : measure_measurable Leb B.
  exact: (@borel_regular_borel_measurable R E Leb hm (@euclidean_lebesgue_borel_regular R m)
    B (open_borel_set (@metric_open_ball_open R E a r))).
have hSub : B `<=` C by move=> x hx; exact: ltW hx.
have hD := @euclidean_positive_ball_shell_null R m a r hr.
apply: funext=> S.
rewrite /measure_restrict.
have h := hB (C `&` S).
have e0 : (C `&` S) `&` B = B `&` S.
  apply/seteqP; split.
  - by move=> x [[_ hx] hBx]; split.
  by move=> x [hBx hx]; repeat split=> //; exact: hSub x hBx.
have hE : Leb ((C `&` S) `\` B) = 0%E.
  apply: (@measure_null_subset R E Leb hm _ (C `\` B) _ hD).
  by move=> x [[hCx _] hBx]; split.
by rewrite e0 hE adde0 in h.
Qed.
End StampacchiaClosedBallRestriction.
