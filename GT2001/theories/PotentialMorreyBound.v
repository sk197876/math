(** Gilbarg and Trudinger (2001), Theorem 7.26(ii), p. 174.
    On a ball, the classical oscillation estimate and the mean
    magnitude estimate give the scaled supremum bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes EuclideanBallVolume
  NormDifferentialUP NormClassOneUP AdmissibleDeformationRectifiableRestriction
  RealPower MeasureUP MeasureRestriction MeasureAlmostUP ConjugateExponents
  TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import SobolevClassicalGradient SobolevLonePassage.
From GT2001 Require Import PotentialMorreyLocal PotentialMorreyValueBound.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MorreyBound.
Variables (R : realType) (n : nat) (p r : R).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation X := (R_n R n).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hX)).
Local Notation T := (inner_metric_space hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation omega := (@euclidean_unit_ball_volume R n).
Variable c : T.
Local Notation U := [set y : T | NX (y-c) < r].
Local Notation K := [set y : XT | NX (y-c) <= r].
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation m := (omega * r^+n).
Local Notation q := (finite_conjugate_exponent p).
Local Notation eta := (n%:R+(1-n%:R)*q).
Local Notation gamma := (1-n%:R/p).
Local Notation C := ((2:R)^+n/(n%:R*omega)).
Local Notation factor := (real_power ((n%:R*omega)*eta^-1) q^-1).
Variable O : set X.
Variable hO : forall x, O x -> norm_domain_interior NX O x.
Variables (u : X -> R^o) (D : X -> Hom X R^o).
Local Notation f := (fun y : T => NX (@gt_classical_gradient R n D y)).
Local Notation L t := (total_scalar_lp mu t%:E).
Local Notation N t := (finite_total_scalar_lp_norm mu t%:E).

Section MixedExponents.
Variable t : R.
Local Notation tq := (finite_conjugate_exponent t).

Theorem gt_7_26_local_class_one_ball_value_bound_mixed :
  (0 < n)%N -> 1 < t -> n%:R < p -> 0 < r -> K `<=` O ->
  is_norm_class_one_field NX NS O u D -> L t u ->
  forall x, U x ->
    `|u x| <= (real_power m tq^-1 * N t u)/m
      + (2*C*factor)*real_power r gamma*N p f.
Proof.
move=> hn ht hp hr hKO hD hu x hx.
have hVol : Leb U = m%:E.
  have e : U = [set y : T | `|y-c| < r].
    by apply/seteqP; split=> z /=; rewrite inner_norm_topologyE.
  by rewrite e; exact: euclidean_ball_measure.
have hMass : mu setT = m%:E by rewrite /measure_restrict setIT.
have hm0 : 0 < m by rewrite mulr_gt0 ?exprn_gt0 //; exact: (euclidean_unit_ball_volumeE R n).2.
have [a [ha hA]] := @gt_7_5_finite_mass_lone_bound R T mu hm t ht m u (ltW hm0) hMass hu.
have [_ hOsc] := @gt_7_17_local_class_one_ball_oscillation R n p r c O hO u D hn hp hr hKO hD.
have h := @gt_7_26_oscillation_mean_value_bound R T mu hm U u m _ a
  hm0 hMass (@measure_restrict_almost_everywhere_set R T Leb hLeb U) ha hOsc x hx.
apply: le_trans h _.
rewrite lerD2r.
have hi : 0 <= m^-1 by rewrite invr_ge0 ltW.
exact: (ler_wpM2r hi (le_trans (ler_norm a) hA)).
Qed.
End MixedExponents.

Theorem gt_7_26_local_class_one_ball_value_bound :
  (0 < n)%N -> n%:R < p -> 0 < r -> K `<=` O ->
  is_norm_class_one_field NX NS O u D -> L p u ->
  forall x, U x ->
    `|u x| <= (real_power m q^-1 * N p u)/m
      + (2*C*factor)*real_power r gamma*N p f.
Proof.
move=> hn hp hr hKO hD hu.
have hp1 : 1 < p by apply: le_lt_trans _ hp; rewrite ler1n.
exact: (@gt_7_26_local_class_one_ball_value_bound_mixed p hn hp1 hp hr hKO hD hu).
Qed.
End MorreyBound.
