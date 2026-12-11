(** Allard (1972), proof of 6.3, p. 458. The strict
    failure of a closed-ball bound persists when the
    centre moves and the radius increases slightly.
    Federer 2.9.14 gives this form of the measurability
    argument for the good centres in 6.3. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology normedtype lra.
From Federer Require Import MetricClosedBalls ClosedBallMeasureContinuity
  CoveringFamilyLaws CoveringFamilyUP MeasureDerivationContext MeasureUP MeasureBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessBadLocus.
Variables (R : realType) (X : metricType R).
Variables (mu eta : set X -> \bar R) (gamma rmax : R).
Local Notation Ball := (@metric_closed_ball R X).

Theorem allard_6_3_bad_ball_locus_open :
  is_derivation_measure mu -> is_measure eta -> 0 < gamma ->
  open [set x | exists r, 0 < r < rmax /\ (gamma%:E * mu (Ball x r) < eta (Ball x r))%E].
Proof.
move=> derivation_mu measure_eta gamma0.
rewrite openE=> a [r [/andP [r0 rmax_r] failure]].
have measure_mu := derivation_measure_law derivation_mu.
have positive_mu := measure_nonnegative measure_mu (Ball a r).
have finite_mu : mu (Ball a r) \is a fin_num.
  rewrite (ge0_fin_numE positive_mu).
  exact: (@derivation_measure_bounded_finite R X mu derivation_mu _ (covering_closed_ball_bounded a (ltW r0))).
pose m := fine (mu (Ball a r)).
have mass := fineK finite_mu.
have [t [mt gt]] : exists t : R, m < t /\ (gamma%:E * t%:E < eta (Ball a r))%E.
  move: failure; rewrite -mass -EFinM -/m.
  case: (eta (Ball a r))=> [v| |]; last by rewrite ltNge leNye.
  - rewrite lte_fin=> small.
    have mv : m < v/gamma by rewrite ltr_pdivlMr // mulrC.
    exists ((m+v/gamma)/2); split; first lra.
    rewrite -EFinM lte_fin mulrC -ltr_pdivlMr //; lra.
  - move=> _; exists (m+1); by rewrite ltrDl ltr01 -EFinM ltey.
have [h [h0 near_mass]] := @closed_ball_mass_right_neighbourhood R X mu a r t%:E
  derivation_mu (ltW r0) (ltac:(by rewrite -mass lte_fin -/m)).
pose e := Num.min (h/2) ((rmax-r)/2).
have h20 : 0 < h/2 by rewrite divr_gt0 // ltr0n.
have r20 : 0 < (rmax-r)/2 by rewrite divr_gt0 ?subr_gt0 // ltr0n.
have e0 : 0 < e by rewrite /e lt_min h20 r20.
have eh : e <= h/2 by rewrite /e ge_min lexx.
have er : e <= (rmax-r)/2 by rewrite /e ge_min lexx orbT.
apply: (metricType_numDomainType.nbhs_mdistP a _).2.
exists e=> // x ax.
have small_ball : Ball a r `<=` Ball x (r+e).
  move=> z hz; apply: le_trans (metric_triangle x a z) _.
  change (mdist x a + mdist a z <= r+e).
  rewrite (metric_sym x a) [r+e]addrC; exact: lerD (ltW ax) hz.
have large_ball : Ball x (r+e) `<=` Ball a (r+h).
  move=> z hz; apply: le_trans (metric_triangle a x z) _.
  apply: le_trans (lerD (ltW ax) hz) _; lra.
have mass_near := le_lt_trans (measure_mono measure_mu large_ball) near_mass.
have eta_near := measure_mono measure_eta small_ball.
exists (r+e); split; first by apply/andP; split; lra.
have g0 : (0 <= gamma%:E)%E by rewrite lee_fin ltW.
exact: le_lt_trans (lee_wpmul2l g0 (ltW mass_near)) (lt_le_trans gt eta_near).
Qed.

End CompactnessBadLocus.
