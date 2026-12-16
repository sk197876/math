(** Menne (2013), Theorem 3.4, first reduction. For the
    exponent p above the space dimension, a quadratic Sobolev
    value with Lp weak derivatives belongs to W^{1,p} on the ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanLebesgueHaar EuclideanBallVolume InnerNormedTopology InnerNorm InnerMetric
  RealNormUP MeasureUP MeasureRestriction MeasureLpInfinityInterval
  MeasureLpCountableMeasurability MeasureLpMembershipUP MeasureLpNorm
  MeasureEssentialNorm MeasurableRealNormed TotalScalarLpUP MeasureExponentDomain.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevSpaces
  SobolevFirstOrderCoordinateTrace PotentialMorreyMollification PotentialMorreyWeakMixedBall.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletValueHigherLp.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation X := (R_n R m).
Local Notation T := (inner_metric_space hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Variables (a : T) (r p : R).
Local Notation B := [set x : T | NX (x-a) < r].
Local Notation hU := (@gt_ball_norm_domain_interior R m a r).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu := (measure_restrict Leb B).
Local Notation hm := (measure_restrict_is_measure hLeb B).
Local Notation L t := (total_scalar_lp mu t%:E).

Theorem menne_3_4_higher_lp_from_gradient (u : X -> R) (F : 'I_m -> X -> R) :
  (0 < m)%N -> 0 < r -> 2 <= p -> m%:R < p ->
  L 2 u ->
  (forall j, L p (F j) /\ has_weak_derivative hU (gt_one_coordinate_multiindex j) u (F j)) ->
  @in_sobolev_space R m B hU 1%N p u.
Proof.
move=> hmPos hr hp hMp hu hF.
have hTwo : (1:R) < 2 := ltr1n R 2.
have hp1 := lt_le_trans hTwo hp.
have [_ [hInf _]] := @gt_7_26_weak_ball_mixed_essential_value_bound R m a p r 2 u F
  hmPos hMp hTwo hr hu hF.
have hFin : (measure_lp_norm mu NS p (total_scalar_function u) < +oo)%E.
  exact: (@measure_lp_infinity_exponent_interval R T R^o NS GS mu hm 2 p
    (total_scalar_function u) (ltW hTwo) hp hu.2.1 hu.2.2.1 hInf.2.2.1).
have hMeas := @measurable_real_function_in_normed_space R T mu hm (total_scalar_function u) hu.2.1.
have huP : L p u.
  apply: (@total_scalar_lp_finite_equivalence R T mu hm p _).2.
  split; first exact: ltW hp1.
  split; first exact hMeas.
  split; first exact hFin.
  exact: (@finite_lp_norm_countably_measurable R T R^o NS GS mu hm p (total_scalar_function u)
    (ltW hp1) hu.2.1 hFin).
pose v := @euclidean_unit_ball_volume R m * r^+m.
have hv : 0 <= v := mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2) (exprn_ge0 _ (ltW hr)).
have hVol : mu setT=v%:E.
  rewrite /measure_restrict setIT.
  have e : B=[set x : T | `|x-a| < r].
    by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE.
  by rewrite e; exact: euclidean_ball_measure.
exists (@gt_7_22_first_order_coordinate_family R m u F).
apply: (@gt_7_22_first_order_coordinate_familyW R m B hU
  (@gt_ball_lebesgue_measurable R m a r) p v u F hp1 hv hVol huP).
by move=> i; split; [exact: (hF i).2|exact: (hF i).1].
Qed.
End DirichletValueHigherLp.
