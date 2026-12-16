(** MK2, Lemma 9.12, first two derivative estimates.
    The low-order estimate of 7.6 controls the first derivative
    on the quarter ball. The order-two term in its Schauder sum
    controls the second derivative on the sixteenth ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric EuclideanHomOperator
  MetricClosedBalls CoveringFamilyUP CurrentMapDifferential
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearNorm
  RegularityStatement HoQualitative HoStatement HoScaledNormLaws.
From MK2 Require Import AreaSchauderFinalEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySolutionDerivativeBounds.
Variables (R : realType) (k l : nat).
Local Notation E d := (R_n R d).
Local Notation hP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (hP d)).
Local Notation hN d := (inner_norm_real_norm (hP d)).
Local Notation X := (inner_metric_space (hP k)).
Local Notation Z j := (@ContinuousMultilinear.space R j (E k) (E l) (N k) (N l) (hN k) (hN l)).
Local Notation ZN j := (@ContinuousMultilinear.norm R j (E k) (E l) (N k) (N l) (hN k) (hN l)).
Local Notation laws j := (@ContinuousMultilinear.laws R j (E k) (E l) (N k) (N l) (hN k) (hN l)).
Local Notation ZM j := (ho_jet_metric R k l j).
Local Notation onorm := (@euclidean_operator_norm R k l).
Local Notation OM := (real_norm_metric_space (@euclidean_operator_norm_is_norm R k l)).
Variables (v : E k -> E l) (s : R).
Local Notation rho := (32*s).
Local Notation U := (@metric_open_ball R X (0:X) rho).
Local Notation B r := (@metric_closed_ball R X (0:X) r).
Local Notation D := (@current_map_differential R k l U v).
Local Notation ZD j := (@regularity_jet R k (E l) _ (hP l) U v j).
Local Notation high j := (@ho_scaled_norm R X (ZM j) (ZN j) (ZD j) (B (rho/16)) rho (1/2)).

Theorem mk2_9_12_comparison_derivative_bounds (a b : R) :
  0 < s ->
  (@ho_scaled_norm R X OM onorm D (B (rho/4)) rho (1/2) <= a%:E)%E ->
  (@mk2_7_6_sixteenth_ball_sum R k l v (0%R:X) rho 2 <= b%:E)%E ->
  [ /\ (forall x, B (4*s) x -> onorm (D x) <= a),
    (forall y, B (2*s) y -> rho*ZN 2%N (ZD 2%N y) <= b) &
    forall x y, B (4*s) x -> B (2*s) y ->
      onorm (D x)+rho*ZN 2%N (ZD 2%N y) <= a+b ].
Proof.
move=> s0 low_estimate high_estimate.
have scale0 : 0 < (32:R) by rewrite ltr0n.
have rho0 : 0 < rho := mulr_gt0 scale0 s0.
have compare x : B (4*s) x -> B (rho/4) x.
  move=> hx; apply: le_trans hx _.
  have equal : rho/4 = 8*s by field.
  by rewrite equal (ler_pM2r s0) ler_nat.
have small_radius : rho/16 = 2*s by field.
have low x : B (4*s) x -> onorm (D x) <= a.
  move=> bx.
  have lower := @ho_scaled_norm_ge_value R X OM onorm D _ rho (1/2) x (compare x bx).
  by move: (le_trans lower low_estimate); rewrite lee_fin.
have low_positive : (0 <= high 1%N)%E.
  have origin : B (rho/16) 0.
    by change (is_true (mdist (0:X) 0 <= rho/16)); rewrite mdistxx small_radius mulr_ge0 ?ler0n ?ltW.
  have lower := @ho_scaled_norm_ge_value R X (ZM 1%N) (ZN 1%N)
    (ZD 1%N) _ rho (1/2) 0 origin.
  apply: le_trans _ lower; rewrite lee_fin.
  exact: (real_seminorm_nonnegative (continuous_multilinear_norm_is_norm (hN l) (laws 1%N)).1 (ZD 1%N 0)).
have high_only : (rho%:E*high 2%N <= b%:E)%E.
  move: high_estimate; rewrite /mk2_7_6_sixteenth_ball_sum big_nat_recr //= big_nat1.
  rewrite expr0 expr1 ?EFin1 ?mul1e ?add0e => sum_bound.
  apply: le_trans _ sum_bound.
  by rewrite -[X in (X <= _)%E]add0e; exact: leeD low_positive (lexx _).
have high_bound y : B (2*s) y -> rho*ZN 2%N (ZD 2%N y) <= b.
  move=> by_y.
  have inside : B (rho/16) y by rewrite small_radius.
  have lower := @ho_scaled_norm_ge_value R X (ZM 2%N) (ZN 2%N)
    (ZD 2%N) _ rho (1/2) y inside.
  have rho_nonnegative : (0 <= rho%:E)%E by rewrite lee_fin (ltW rho0).
  have scaled := lee_wpmul2l rho_nonnegative lower.
  by move: (le_trans scaled high_only); rewrite -EFinM lee_fin.
split=> // x y bx by'; exact: lerD (low x bx) (high_bound y by').
Qed.

End DecaySolutionDerivativeBounds.
