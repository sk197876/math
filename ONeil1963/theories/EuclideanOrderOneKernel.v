(** O'Neil (1963), Theorem 2.6. For the order-one convolution
    kernel on Euclidean space, compute the distribution by the volume
    of the punctured ball. This kernel is used in Menne (2012), 6.1. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology num_normedtype pseudometric_normed_Zmodule normed_module ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume
  InnerMetric InnerNormedTopology ApproximateDifferentialAffine MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureNullModification
  RealPower RealPowerContinuity RealPowerNaturalHausdorff RealPowerPositiveBaseIterate RealPowerDivision.
From ONeil1963 Require Import DistributionRearrangement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EuclideanOrderOneKernel.
Variables (R : realType) (m : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation d := ((m%:R-1):R).
Local Notation kernel := (fun z : E => real_power `|z| (-d)).

Theorem oneil_2_6_order_one_kernel_distribution (t : R) :
  (1 < m)%N -> 0 < t ->
  oneil_1_2_distribution Leb kernel t =
    (@euclidean_unit_ball_volume R m * real_power t (- (m%:R/d)))%:E.
Proof.
move=> m1 t0.
have d0 : 0 < d by rewrite subr_gt0 ltr1n.
pose rho := real_power t^-1 d^-1.
have t_inv0 : 0 < t^-1 by rewrite invr_gt0.
have rho0 : 0 < rho := @real_power_strictly_positive R t^-1 d^-1 t_inv0.
have power_rho : real_power rho d = t^-1.
  by rewrite /rho (@real_power_positive_base_iterate R _ _ _ t_inv0) mulVf ?gt_eqF // real_power_one_exponent ?ltW.
pose B := [set z : E | `|z-0| < rho].
have identity : [set z : E | t < `|kernel z|] = B `\` [set (0:E)].
  have level z (z0 : z != 0) : (t < `|kernel z|) = (`|z-0| < rho).
    have positive : 0 < `|z| by rewrite normr_gt0.
    have power0 := @real_power_strictly_positive R `|z| d positive.
    rewrite ger0_norm ?real_power_nonnegative // (@real_power_negative_exponent R `|z| d positive) subr0.
    rewrite -[ltLHS]invrK (@ltf_pV2 R _ _ t_inv0 power0) -power_rho.
    by rewrite !ltNge (@real_power_order_embedding R rho `|z| d (ltW rho0) (ltW positive) d0).
  apply/seteqP; split=> z.
  - move=> above.
    have z0 : z != 0.
      apply/eqP=> equal; move: above.
      by rewrite /mkset equal normr0 real_power_zero_base ?oppr_eq0 ?gt_eqF // normr0 ltNge ltW.
    split; first by move: above; rewrite /mkset level.
    by move=> equal; move: z0; rewrite equal eqxx.
  move=> [inside different].
  have z0 : z != 0 by apply/eqP.
  by rewrite /mkset level.
have null_at_origin n : (0 < n)%N ->
    @euclidean_lebesgue_measure R n [set (0:inner_metric_space (@euclidean_inner_productP R n))] = 0%E.
  by case: n=> [//|n _]; exact: (@positive_euclidean_singleton_null R n 0).
have null_origin := null_at_origin m (ltn_trans (ltn0Sn 0) m1).
have same : Leb (B `\` [set (0:E)]) = Leb B.
  apply: (@measure_null_modification_value R E Leb (@euclidean_lebesgue_is_measure R m)
    _ _ [set (0:E)] null_origin).
  by move=> z nonzero; split; [case|move=> Bz; split].
rewrite /oneil_1_2_distribution identity same /B (@euclidean_ball_measure R m 0 rho rho0).
congr (_%:E).
congr (_ * _).
rewrite -[LHS]real_power_natural_exponent ?ltW // /rho
  (@real_power_positive_base_iterate R _ _ _ t_inv0) (@real_power_inverse_base R t _ t0)
  -(@real_power_negative_exponent R t _ t0).
by rewrite mulrC.
Qed.

End EuclideanOrderOneKernel.
