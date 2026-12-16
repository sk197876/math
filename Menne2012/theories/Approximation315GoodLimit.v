(** Menne (2010), proof of Lemma 3.15(5), p. 395, and Federer 2.9.14,
    p. 159. The two good-ball inequalities persist under limits of
    good centres. A strict failure persists when the radius is
    increased slightly and the centre moves within that increase. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology lra.
From Federer Require Import MetricClosedBalls ClosedBallMeasureContinuity
  CoveringFamilyLaws MeasureDerivationContext MeasureUP MeasureBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BadBallOpenness.
Variables (R : realType) (X : metricType R).
Variables (mu eta : set X -> \bar R) (F : \bar R -> \bar R) (d : R).
Local Notation Ball := (@metric_closed_ball R X).
Hypotheses (derivation_mu : is_derivation_measure mu) (measure_eta : is_measure eta)
  (monotone_F : forall a b, (0 <= a -> a <= b -> F a <= F b)%E)
  (right_F : forall a b, (0 <= a)%E -> (a < +oo)%E -> (F a < b)%E ->
    exists t, (a < t /\ F t < b)%E).

(** Source for [menne_3_15_bad_ball_locus_open]: Menne (2010), proof
    of Lemma 3.15(5), p. 395. The radius perturbation of Federer
    2.9.14 applies to a monotone right-continuous mass threshold. *)
Lemma menne_3_15_bad_ball_locus_open :
  open [set x | exists r, 0 < r < d /\ (F (mu (Ball x r)) < eta (Ball x r))%E].
Proof.
rewrite openE=> a [r [/andP [r0 rd] bad]].
have measure_mu := derivation_measure_law derivation_mu.
have mu0 := measure_nonnegative measure_mu (Ball a r).
have mu_finite := @derivation_measure_bounded_finite R X mu derivation_mu
  (Ball a r) (covering_closed_ball_bounded a (ltW r0)).
have [t [rt Ft]] := right_F mu0 mu_finite bad.
have [h [h0 near_mass]] := closed_ball_mass_right_neighbourhood derivation_mu (ltW r0) rt.
pose e := Num.min (h/2) ((d-r)/2).
have h20 : 0 < h/2 by rewrite divr_gt0 // ltr0n.
have d20 : 0 < (d-r)/2 by rewrite divr_gt0 ?subr_gt0 // ltr0n.
have e0 : 0 < e by rewrite /e lt_min h20 d20.
have eh : e <= h/2 by rewrite /e ge_min lexx.
have ed : e <= (d-r)/2 by rewrite /e ge_min lexx orbT.
apply: (metricType_numDomainType.nbhs_mdistP a _).2.
exists e=> // x ax.
have small_ball : Ball a r `<=` Ball x (r+e).
  move=> z hz; apply: le_trans (metric_triangle x a z) _.
  change (mdist x a + mdist a z <= r+e).
  rewrite (metric_sym x a) [r+e]addrC; exact: lerD (ltW ax) hz.
have large_ball : Ball x (r+e) `<=` Ball a (r+h).
  move=> z hz; apply: le_trans (metric_triangle a x z) _.
  have bound := lerD (ltW ax) hz.
  apply: le_trans bound _; lra.
have mass_near := le_lt_trans (measure_mono measure_mu large_ball) near_mass.
have eta_near := measure_mono measure_eta small_ball.
exists (r+e); split; first by apply/andP; split; lra.
have F_le : (F (mu (Ball x (r+e))) <= F t)%E.
  exact: (@monotone_F (mu (Ball x (r+e))) t (measure_nonnegative measure_mu _) (ltW mass_near)).
exact: le_lt_trans F_le (lt_le_trans Ft eta_near).
Qed.

End BadBallOpenness.

From Federer Require Import RealPower RealPowerContinuity ExtendedPositivePower
  MetricDensities EuclideanInnerProduct InnerMetric.
From Menne2010 Require Import MultilayerStatements ApproximationStatement.
From Menne2012 Require Import Approximation315Balls.

Section Thresholds.
Variable R : realType.

Local Lemma power_threshold_right (epsilon p a b : R) :
  0 < epsilon -> 0 <= p -> 0 <= a -> epsilon * real_power a p < b ->
  exists t, a < t /\ epsilon * real_power t p < b.
Proof.
move=> epsilon0 p0 a0 upper.
case: (eqVneq p 0)=> [p_zero|p_nonzero].
  exists (a+1); split; first by rewrite ltrDl.
  by rewrite !p_zero !real_power_zero_exponent in upper *.
have pp : 0 < p by rewrite lt_def p_nonzero p0.
have gap : real_power a p < b/epsilon by rewrite ltr_pdivlMr // mulrC.
pose e := b/epsilon - real_power a p.
have e0 : 0 < e by rewrite /e subr_gt0.
have [d d0 nearby] := real_power_local_bound a0 pp e0.
pose t := a + d/2.
have hd2 : 0 < d/2 by rewrite divr_gt0 // ltr0n.
have at_bound : a < t by rewrite /t ltrDl.
exists t; split=> //.
have t0 := le_trans a0 (ltW at_bound).
have close : `|a-t| < d by rewrite /t opprD addrA subrr add0r normrN ger0_norm ?ltW //; lra.
have power_close := nearby t t0 close.
have bound := ler_norm (real_power t p - real_power a p).
rewrite -normrN opprB in bound.
rewrite mulrC -ltr_pdivlMr //.
have := le_lt_trans bound power_close.
rewrite /e; lra.
Qed.

Local Lemma extended_power_threshold_right (epsilon p : R) (a b : \bar R) :
  0 < epsilon -> 0 <= p -> (0 <= a)%E -> (a < +oo)%E ->
  (epsilon%:E * extended_positive_power a p < b)%E ->
  exists t, (a < t /\ epsilon%:E * extended_positive_power t p < b)%E.
Proof.
move=> epsilon0 p0 a0 afin upper.
have af : a \is a fin_num by rewrite (ge0_fin_numE a0).
move: upper; rewrite -(fineK af) /= -EFinM.
case: b=> [b| |]; last by rewrite ltNge leNye.
- rewrite lte_fin=> upper.
  have [t [at_bound tu]] := power_threshold_right epsilon0 p0 (fine_ge0 a0) upper.
  by exists t%:E; rewrite -(fineK af) /= -EFinM !lte_fin.
- move=> _; exists (fine a+1)%:E; split.
  + by rewrite -(fineK af) lte_fin ltrDl.
  + by rewrite /= -EFinM ltey.
Qed.

Local Lemma extended_linear_threshold_right (epsilon : R) (a b : \bar R) :
  0 < epsilon -> (0 <= a)%E -> (a < +oo)%E -> (epsilon%:E * a < b)%E ->
  exists t, (a < t /\ epsilon%:E * t < b)%E.
Proof.
move=> epsilon0 a0 afin upper.
have af : a \is a fin_num by rewrite (ge0_fin_numE a0).
move: upper; rewrite -(fineK af) -EFinM.
case: b=> [b| |]; last by rewrite ltNge leNye.
- rewrite lte_fin=> upper.
  have at_bound : fine a < b/epsilon by rewrite ltr_pdivlMr // mulrC.
  pose t := (fine a + b/epsilon) / 2.
  have ta : fine a < t by rewrite /t; lra.
  have tb : t < b/epsilon by rewrite /t; lra.
  exists t%:E; split.
  + by rewrite -(fineK af) lte_fin.
  + by rewrite -EFinM lte_fin mulrC -ltr_pdivlMr.
- move=> _; exists (fine a+1)%:E; split.
  + by rewrite -(fineK af) lte_fin ltrDl.
  + by rewrite -EFinM ltey.
Qed.

End Thresholds.

Section CylinderGoodLimit.
Variables (R : realType) (n m : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R (n+m))).
Variables (mu eta tau : set X -> \bar R) (C : set X) (r epsilon : R).
Local Notation B := (menne_3_15_bad_set mu eta tau C r epsilon).
Local Notation pos := [set x : X | (0 < upper_metric_density n mu x)%E].
Local Notation A := (C `\` B).
Local Notation Ball := (@metric_closed_ball R X).
Local Notation p := (1-n%:R^-1).

(** Source for [menne_3_15_good_limit]: Menne (2010), proof of Lemma
    3.15(5), p. 395. The closure of positive-density good points
    still lies in A, by the two open bad-ball loci. *)
Theorem menne_3_15_good_limit :
  is_derivation_measure mu -> is_measure eta -> is_measure tau ->
  closed C -> 0 < epsilon -> closure (A `&` pos) `<=` A.
Proof.
move=> derivation_mu measure_eta measure_tau closed_C epsilon0.
pose BadV := [set x | exists t, 0 < t < 2*r /\
  (epsilon%:E * extended_positive_power (mu (Ball x t)) p < eta (Ball x t))%E].
pose BadT := [set x | exists t, 0 < t < 2*r /\ (epsilon%:E * mu (Ball x t) < tau (Ball x t))%E].
have c0 : (0 <= epsilon%:E)%E by rewrite lee_fin ltW.
have p0 : 0 <= p := @menne_exponent_nonneg R n.
have open_BadV : open BadV.
  apply: (@menne_3_15_bad_ball_locus_open R X mu eta
    (fun z => epsilon%:E * extended_positive_power z p)%E (2*r) derivation_mu measure_eta).
  - move=> a b a0 ab; apply: lee_wpmul2l=> //.
    exact: menne_power_monotone p0 a0 ab.
  - by move=> a b; exact: extended_power_threshold_right epsilon0 p0.
have open_BadT : open BadT.
  apply: (@menne_3_15_bad_ball_locus_open R X mu tau
    (fun z => epsilon%:E * z)%E (2*r) derivation_mu measure_tau).
  - move=> a b _ ab; exact: (@lee_wpmul2l R epsilon%:E c0 a b ab).
  - by move=> a b; exact: extended_linear_threshold_right epsilon0.
have closed_set : closed (C `&` ~` (BadV `|` BadT)).
  apply: closedI closed_C _.
  exact: open_closedC (openU open_BadV open_BadT).
have subset_closed : A `&` pos `<=` C `&` ~` (BadV `|` BadT).
  move=> x [[Cx nBx] posx]; split; first exact: Cx.
  by move=> bad; apply: nBx; split=> //; split.
move=> x hx.
have h := closureS subset_closed hx.
rewrite -((closure_id _).1 closed_set) in h.
by move: h=> [Cx no_bad]; split=> //; move=> [_ [_ bad]]; exact: no_bad.
Qed.

End CylinderGoodLimit.
