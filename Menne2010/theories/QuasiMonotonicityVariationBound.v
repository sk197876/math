(** Menne (2010), proof of Lemma 3.9, p. 384.
    The variation bounds on interior closed balls bound
    the variation of the outer open ball by an increasing exhaustion. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  CoveringFamilyUP MetricClosedBalls MetricSubsetBackground MeasureUP MeasureBasic
  MeasureContinuityBelow StieltjesContinuityPoints ExtendedPositivePower RealPower.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardLocalWeightRegularity AllardCompactnessStatement AllardSuperlevelVariationOpen.
From Menne2010 Require Import ConeLowerBoundProof.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section QuasiMonotonicityVariationBound.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1+l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation GB := (grassmann_bundle R m k.+1).
Local Notation pi := (@grassmann_bundle_point R m k.+1).
Variables (a : X) (r : R).
Local Notation O := (@metric_open_ball R X a).
Local Notation K := (@metric_closed_ball R X a).
Local Notation U := (O r).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R m k.+1 U V).
Local Notation eta := (@allard_local_total_first_variation R m k.+1 U V).
Local Notation exponent := (1-k.+1%:R^-1).

Theorem menne_3_9_ball_variation_bound (epsilon M : R) :
  0 < r -> allard_local_varifold V -> 0 <= epsilon -> 0 <= M -> (mu U <= M%:E)%E ->
  (forall rho, 0 < rho < r -> (eta (K rho) <= epsilon%:E * extended_positive_power (mu (K rho)) exponent)%E) ->
  (eta U <= (epsilon*real_power M exponent)%:E)%E.
Proof.
move=> r0 is_V eps0 M0 mass variation.
have measure_mu := allard_local_weight_is_measure is_V.
have measure_eta := allard_local_total_first_variation_is_measure is_V.
have bound_closed rho : 0 < rho < r -> (eta (K rho) <= (epsilon*real_power M exponent)%:E)%E.
  move=> range; have [_ rho1] := andP range.
  have sub : K rho `<=` U by move=> x close; exact: le_lt_trans close rho1.
  have mu_upper := le_trans (measure_mono measure_mu sub) mass.
  have mu_fin : mu (K rho) \is a fin_num.
    rewrite ge0_fin_numE; last exact: measure_nonnegative measure_mu _.
    exact: le_lt_trans mu_upper (ltry _).
  have mu0 := measure_nonnegative measure_mu (K rho).
  have bound := variation rho range.
  rewrite -(fineK mu_fin) lee_fin in mu_upper mu0.
  rewrite -(fineK mu_fin) /= -EFinM in bound.
  apply: le_trans bound _; rewrite lee_fin.
  exact: (@ler_wpM2l R epsilon eps0 _ _ (menne_power_monotone (ltn0Sn k) mu0 mu_upper)).
pose radius i : R := r-r/(i.+2%:R : R).
have den_positive i : 0 < (i.+2%:R : R) by rewrite ltr0n.
have r_range i : 0 < radius i < r.
  have quotient0 := divr_gt0 r0 (den_positive i).
  have smaller : r/(i.+2%:R:R) < r.
    by rewrite ltr_pdivrMr // -[r in ltLHS]mulr1 ltr_pM2l // ltr1n.
  by rewrite /radius subr_gt0 smaller ltrBlDr ltrDl quotient0.
have increasing i j : (i<=j)%N -> O (radius i) `<=` O (radius j).
  move=> ij x close.
  apply: lt_le_trans close _.
  have inverse_le : (j.+2%:R:R)^-1 <= (i.+2%:R:R)^-1.
    by rewrite (@lef_pV2 R _ _ (den_positive j) (den_positive i)) ler_nat.
  change (is_true (radius i <= radius j)).
  by rewrite /radius lerD2l lerN2 (ler_pM2l r0).
have exhausts : (\bigcup_i O (radius i)) = U.
  apply/seteqP; split=> x.
  - move=> [i _ close]; exact: lt_trans close (andP (r_range i)).2.
  - move=> Ux.
    pose d := r-mdist a x.
    have d0 : 0 < d by rewrite /d subr_gt0.
    have ratio0 : 0 < r/d by rewrite divr_gt0.
    pose i := Num.bound (r/d).
    have arch := archi_boundP (ltW ratio0).
    have beyond : r/d < (i.+2%:R:R).
      by apply: lt_le_trans arch _; rewrite ler_nat; exact: leq_trans (leqnSn i) (leqnSn i.+1).
    have small : r/(i.+2%:R:R) < d.
      by rewrite ltr_pdivrMr // mulrC -ltr_pdivrMr.
    exists i=> //; change (is_true (mdist a x < r-r/(i.+2%:R:R))).
    by move: small; rewrite /d ltrBrDr -ltrBrDl.
have measurable i : measure_measurable eta (O (radius i)).
  exact: slice_local_variation_measurable is_V (@metric_open_ball_open R X a (radius i)).
have convergence := @measure_continuity_below R X eta measure_eta (fun i => O (radius i)) measurable increasing.
rewrite exhausts in convergence.
apply: (extended_increases_to_le_bound convergence)=> i.
have sub : O (radius i) `<=` K (radius i) by move=> x hx; exact: ltW hx.
exact: le_trans (measure_mono measure_eta sub) (bound_closed (radius i) (r_range i)).
Qed.

End QuasiMonotonicityVariationBound.
