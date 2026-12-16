(** Menne (2010), proof of Lemma 3.7, p. 383.
    The closed-ball mass is continuous along weakly convergent
    measures and convergent radii when the limiting sphere is
    null. Divide by the positive Euclidean ball volume. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals ereal topology normedtype sequences normed_module.
From Federer Require Import MetricClosedBalls CoveringFamilyUP MeasureUP EuclideanBallVolume.
From Menne2010 Require Import MovingBallMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MovingBallDensityRatio.
Variables (R : realType) (X : metricType R) (a : X) (k : nat).
Local Notation B := (metric_open_ball a).
Local Notation C := (metric_closed_ball a).
Local Notation denominator r := (euclidean_unit_ball_volume R k*r^+k).
Variables (mu_ : nat -> set X -> \bar R) (mu : set X -> \bar R).

Theorem menne_3_7_moving_ball_density_ratio (r_ : nat -> R) (r : R) :
  is_measure mu -> (forall j, is_measure (mu_ j)) ->
  0 < r < 1 -> (fun j => (r_ j : R^o)) @ \oo --> r ->
  (forall t, 0 < t < 1 -> measure_measurable mu (B t) /\ measure_measurable mu (C t) /\ (mu (C t) < +oo)%E) ->
  mu (C r `\` B r) = 0%E ->
  (forall t, 0 < t < 1 -> (mu (B t) <= limn_einf (fun j => mu_ j (B t)))%E) ->
  (forall t, 0 < t < 1 -> (limn_esup (fun j => mu_ j (C t)) <= mu (C t))%E) ->
  (fun j => (fine (mu_ j (C (r_ j)))/denominator (r_ j) : R^o)) @ \oo -->
    fine (mu (C r))/denominator r.
Proof.
move=> is_mu measure_j range_r converges_r measurable null lower upper.
have mass_limit := @menne_3_7_moving_closed_ball_mass R X a mu_ mu r_ r
  is_mu measure_j range_r converges_r measurable null lower upper.
have mass_finite : mu (C r) \is a fin_num.
  rewrite ge0_fin_numE; last exact: measure_nonnegative is_mu _.
  exact: (measurable r range_r).2.2.
rewrite -(fineK mass_finite) in mass_limit.
have real_mass_limit : (fun j => (fine (mu_ j (C (r_ j))) : R^o)) @ \oo --> fine (mu (C r)).
  exact: fine_cvg mass_limit.
have powers j : (fun i => ((r_ i)^+j : R^o)) @ \oo --> r^+j.
  elim: j=> [|j ih].
  - under eq_fun do rewrite expr0.
    rewrite expr0; exact: cvg_cst.
  - under eq_fun do rewrite exprS.
    rewrite exprS; exact: cvgM converges_r ih.
have denominator_limit : (fun i => (denominator (r_ i) : R^o)) @ \oo --> denominator r.
  exact: cvgM (cvg_cst _) (powers k).
have denominator_positive : 0 < denominator r.
  exact: mulr_gt0 (euclidean_unit_ball_volumeE R k).2 (exprn_gt0 k (andP range_r).1).
have denominator_nonzero : denominator r != 0 by rewrite (gt_eqF denominator_positive).
have reciprocal_limit : (fun j => ((denominator (r_ j))^-1 : R^o)) @ \oo --> (denominator r)^-1.
  exact (@cvgV R nat \oo _ (fun j => denominator (r_ j)) (denominator r)
    denominator_nonzero denominator_limit).
exact (cvgM real_mass_limit reciprocal_limit).
Qed.

End MovingBallDensityRatio.
