(** Allard (1972), use of 4.12(1)–(2) in 5.5(1), p. 451.
    At a point where the (k-1)-dimensional upper density of
    the variation is zero, the variations of the blowups tend
    to zero on every open ball of fixed radius. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals ereal topology normedtype sequences lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricClosedBalls CoveringFamilyUP EuclideanBallVolume MetricDensities PositiveRadiusFiniteApproximation
  MeasureUP MeasureBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology
  AllardFirstVariationFunctional AllardFirstVariationBlowup AllardVarifoldBlowup AllardExtendedLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TangentSequenceVariation.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation B := (@metric_closed_ball R X).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Variables (W : set GB -> \bar R) (a : X) (c : nat -> R) (s : R).
Local Notation eta := (@total_first_variation R n k.+1).
Local Notation W_ j := (varifold_blowup W a (c j)).
Local Notation G := (metric_open_ball (0:X) s).

Theorem allard_5_5_tangent_sequence_variation :
  is_varifold W -> (forall j, 0 < c j) -> c @ \oo --> +oo -> 0 < s ->
  upper_metric_density k (eta W) a = 0%E ->
  limn_esup (fun j => eta (W_ j) G) = 0%E.
Proof.
move=> is_W c0 infinite s0 density_zero.
apply/le_anti/andP; split.
- apply: limn_esup_le=> b bE0.
  have b0 : 0 < b by move: bE0; rewrite lte_fin.
  pose D := alpha*s^+k.
  have D0 : 0 < D := metric_ball_density_denominator_positive k s0.
  pose e := b/D.
  have e0 : 0 < e by rewrite /e divr_gt0.
  have at_most_zero : (upper_metric_density k (eta W) a <= (0:R)%:E)%E by rewrite density_zero.
  have [d [d0 all_small]] := positive_radius_upper_finite_approximation at_most_zero e0.
  have /cvgryPgt far := infinite.
  apply: (filterS _ (far (s/d)))=> j large.
  have radius0 : 0 < s/c j by rewrite divr_gt0.
  have below : s/c j < d.
    by rewrite ltr_pdivrMr ?c0 // mulrC -ltr_pdivrMr.
  have bound := all_small _ (andb_true_intro (conj radius0 below)).
  have den := metric_ball_density_denominator_positive k radius0.
  rewrite add0r /metric_ball_density inver (gt_eqF den) (lee_pdivrMr _ _ den) -EFinM in bound.
  have affine := @varifold_blowup_first_variation_bound R n k.+1 W a (c j) s is_W (c0 j).
  have power0 : (0 <= (c j^+k.+1/c j)%:E)%E by rewrite lee_fin divr_ge0 ?exprn_ge0 ?ltW.
  apply: le_trans affine _.
  apply: le_trans (lee_wpmul2l power0 bound) _.
  rewrite -EFinM lee_fin.
  have exp_cancel : c j^+k.+1/c j = c j^+k by rewrite exprSr -mulrA mulfV ?gt_eqF // mulr1.
  have pow_cancel : c j^+k*(s/c j)^+k = s^+k.
    by rewrite -exprMn [c j*(s/c j)]mulrC divfK ?gt_eqF.
  have regroup : c j^+k*(e*(alpha*(s/c j)^+k)) = e*(alpha*(c j^+k*(s/c j)^+k)) by ring.
  by rewrite exp_cancel regroup pow_cancel -/D /e divfK ?gt_eqF.
- rewrite limn_esupE; apply: le_ereal_inf_tmp=> _ [N _ <-].
  have nonnegative := total_first_variation_ge0 G (varifold_blowup_varifold a is_W (c0 N)).
  apply: le_trans nonnegative _.
  by apply: ereal_sup_ubound; exists N=> //; exact: leqnn.
Qed.

End TangentSequenceVariation.
