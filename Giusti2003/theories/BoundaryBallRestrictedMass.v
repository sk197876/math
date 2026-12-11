(** Giusti (2003), Theorem 10.3. Every subset of the ball is
    contained in a closed ball of finite Lebesgue measure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerNormedTopology HilbertFormCompactness RealNormUP NormMetric
  EuclideanLebesgueDimensions EuclideanNormClosedBalls MetricClosedBalls
  MeasureUP MeasureBasic MeasureRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Theorem giusti_10_3_ball_restricted_mass (R : realType) m (r : R)
    (P : set (inner_metric_space (@euclidean_inner_productP R m))) :
  0 < r -> (forall x, P x -> `|x| < r) ->
  exists mass, 0 <= mass /\
    (measure_restrict (@euclidean_lebesgue_measure R m) P) setT=mass%:E.
Proof.
move=> hr hP.
pose E := inner_metric_space (@euclidean_inner_productP R m).
pose S := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R m)).
pose Leb := @euclidean_lebesgue_measure R m.
have hm := @euclidean_lebesgue_is_measure R m.
pose K := (metric_closed_ball (0:S) r : set E).
have hSub : P `<=` K.
  rewrite /K euclidean_norm_closed_ballE=> x hx.
  change ((inner_norm (@euclidean_inner_productP R m) (x-0)) <= r).
  by rewrite subr0 -inner_norm_topologyE; exact: ltW (@hP x hx).
have hF : (Leb K < +oo)%E.
  by rewrite /K /Leb (@euclidean_norm_closed_ball_measure R m (0:S) r hr); exact: ltry.
have hNonneg := @measure_nonnegative R E Leb hm P.
have hFinite := le_lt_trans (measure_mono hm hSub) hF.
have hFin : Leb P \is a fin_num by rewrite ge0_fin_numE.
exists (fine (Leb P)); split; first by rewrite -lee_fin fineK.
by rewrite /measure_restrict setIT fineK.
Qed.
