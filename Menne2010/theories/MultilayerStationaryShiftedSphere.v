(** Menne (2010), proof of Lemma 3.12(1), pp. 387–388.
    Translate a unit ball of a stationary parallel-layer varifold
    to the origin and use the sphere-null result of Lemma 3.7. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  MetricClosedBalls CoveringFamilyUP MeasurePushforward MeasureUP MeasureAlmostUP MeasureScaleIntegral.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardVarifoldBlowup AllardIntegralVarifoldBlowup AllardLocalVarifoldSimilarity AllardFirstVariationFunctional.
From Menne2010 Require Import StationaryLayerSphere.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerStationaryShiftedSphere.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation B x t := (@metric_open_ball R X x t).
Local Notation K x t := (@metric_closed_ball R X x t).
Variables (T : projection_grassmann R n k) (V : set GB -> \bar R) (a : X).

Theorem menne_3_12_stationary_shifted_sphere_null r :
  (0 < k)%N -> 0 < r < 1 -> is_integral_varifold V -> is_stationary_in V (B a 1) ->
  measure_almost_everywhere_on V (pi @^-1` B a 1) [set z : GB | z.2 = T] ->
  varifold_weight V (K a r `\` B a r) = 0%E.
Proof.
move=> k0 r_range integral_V stationary plane.
pose W := varifold_blowup V a 1.
pose f := @allard_similarity R n 1 a.
pose fG := @allard_bundle_similarity R n k 1 a.
have integral_W := @allard_integral_varifold_blowup R n k V a 1 ltr01 integral_V.
have distance x : mdist (0:X) (f x : X) = mdist a x.
  by rewrite !inner_metric_distanceE /f /allard_similarity scale1r sub0r opprB.
have pull x s : B (0:X) s (f x) <-> B a s x.
  by rewrite /metric_open_ball /mkset distance.
have pull_unit : f @^-1` B (0:X) 1 = B a 1.
  by apply/seteqP; split=> x; apply (pull x 1).
have bound := @allard_blowup_open_variation R n k V a 1 (B (0:X) 1) integral_V.1 ltr01
  (@metric_open_ball_open R X 0 1).
rewrite expr1n divr1 mul1e -/W -/f pull_unit stationary in bound.
have stationary_W : is_stationary_in W (B (0:X) 1).
  apply/eqP; rewrite eq_le bound /=.
  exact: (@total_first_variation_ge0 R n k W _ integral_W.1).
have plane_W : measure_almost_everywhere_on W (pi @^-1` B (0:X) 1) [set z : GB | z.2 = T].
  rewrite /measure_almost_everywhere_on /W (@allard_blowup_similarity R n k 1 a ltr01 V integral_V.1)
    /measure_scale expr1n mul1e /measure_pushforward -/fG.
  have equal : (fG @^-1` ((pi @^-1` B (0:X) 1) `\` [set z : GB | z.2 = T])) =
      (pi @^-1` B a 1) `\` [set z : GB | z.2 = T].
    apply/seteqP; split=> z [near tg]; split=> //=.
    - exact: (pull z.1 1).1 near.
    - exact: (pull z.1 1).2 near.
  by rewrite equal; exact: plane.
have result := @menne_3_7_stationary_sphere_null R k l W T r k0 r_range integral_W stationary_W plane_W.
rewrite /W (@varifold_blowup_weight R n k V a 1 _ integral_V.1 ltr01) expr1n mul1e in result.
have same : [set x : X | (K (0:X) r `\` B (0:X) r) (1*:(x-a))] = K a r `\` B a r.
  apply/seteqP; split=> x;
    by rewrite /mkset -/(f x) /metric_closed_ball /metric_open_ball /setD /mkset distance.
by rewrite same in result.
Qed.

End MultilayerStationaryShiftedSphere.
