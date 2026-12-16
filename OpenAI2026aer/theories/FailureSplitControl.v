(** OpenAI (2026), Lemma 7.2. Uniform price for the selected cell. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm MetricClosedBalls EuclideanBallVolume MeasureUP.
From OpenAI2026aer Require Import FailureSplitCover.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitControl.
Variables (R : realType) (m Q : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation cb := (@metric_closed_ball R X).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation grow := ((Q%:R+1)*omega*2^+m).
Variables (A C0 v : R).
Local Notation measure := (set X -> \bar R).
Local Notation bound := (grow*2^+m*C0^+2).

(** Source for [aer_failure_split_control]: blueprint ce:failed.
    This assertion uses the two measures with their
    physical normalisations. *)
Definition aer_failure_split_control (D : R) :=
  forall (x : X) (ell b r : R) (mu tau : measure),
    0 < ell -> 0 < b -> 0 < r ->
    128*r*(1+1) <= ell/512 -> ell/512+128*r <= ell/8 ->
    is_measure mu -> is_measure tau ->
    (forall z t, measure_measurable tau (cb z t)) ->
    (tau (cb x (ell/8)) <= (A*b^+2*ell^+m)%:E)%E ->
    ((v*b^+2*ell^+2*ell^+m)%:E <= mu (cb x (ell/512)))%E ->
    (forall z, cb x (ell/512) z ->
      (mu (cb z (r/2)) <= (bound*b^+2*ell^+2*r^+m)%:E)%E) ->
    exists z, [ /\ cb x (ell/512) z,
      ((v/4*b^+2*ell^+2*r^+m)%:E <= mu (cb z (r/2)))%E &
      (tau (cb z (128*r)) <= (D*b^+2*r^+m)%:E)%E ].

(** Source for [aer_failure_split_control_make]: blueprint ce:failed.
    The price is chosen before the radius r and before
    the upper bound on the fitting scale. *)
Theorem aer_failure_split_control_make :
    0 < A -> 0 < C0 -> 0 < v ->
    exists D, 0 < D /\ aer_failure_split_control D.
Proof.
move=> ap cp vp.
have op := (euclidean_unit_ball_volumeE R m).2.
have one : (0:R) < Q%:R+1 by rewrite ltr_wpDl ?ler0n.
have cost : 0 < bound by rewrite !mulr_gt0 ?exprn_gt0 ?ltr0n.
have [D [dp cover]] := @aer_failure_split_cover R m A bound v ap cost vp.
exists D; split=> // x ell b r mu tau ep bp rp.
have width : 8*(ell/512) <= ell by lra.
exact (cover x ell b (ell/512) r mu tau ep bp (divr_gt0 ep (ltr0n R 512)) rp width).
Qed.
End FailureSplitControl.
