(** Kolasiński, Lemmas 9.4 and 9.17, equation (dg:on-X).
    The affine-sheet slope bound for the average places each
    good-base derivative superlevel under a sheet tilt superlevel. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions Hom InnerMetric
  InnerNorm HomSpaceTopology EuclideanHomOperator FiniteCoordinates ApproximateDifferentialUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic.
From Menne2010 Require Import MultiplePoints MatchingMetric AffineMultiplePoints AffineMetricSlope ApproximateAffineUniqueness.
From Menne2012 Require Import MultiplePointAverage.
From MK2 Require Import ComparisonDerivativeTilt.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonBarycentreSuperlevels.
Variables (R : realType) (k l n Q : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation MP := (menne_multiple_point_space (X l) Q).
Variables (A : set (X k)) (C : set (X n)) (p : X n -> X k).
Variables (f : X k -> MP) (Dg : X k -> Hom (E k) (E l)) (tilt : X n -> R).
Local Notation g := (fun x => menne_multiple_point_average (f x)).
Local Notation onorm x := (@euclidean_operator_norm R k l (Dg x)).
Local Notation slope b F := (fine (menne_affine_metric_slope b F (0:E k))).
Local Notation scale := (Num.sqrt (2*Q%:R:R)).
Local Notation target r := (p @` (C `&` [set z | r < scale*tilt z])).
Local Notation model_at x b F := (menne_approximate_affine_model A f x (menne_affine_multiple_point b F)).
Local Notation model_data x b F := (model_at x b F /\
  f x=menne_affine_multiple_point b F 0 /\ has_approximate_differential (N l) A g x (Dg x)).

Theorem mk2_9_17_good_base_barycentre_superlevels (r : R) :
  (0 < k)%N -> (0 < Q)%N ->
  measure_almost_everywhere_on Leb A [set x | exists b F, model_data x b F] ->
  Leb ((A `&` [set x | exists b F, model_at x b F /\ r < slope b F]) `\` target r)=0%E ->
  Leb ((A `&` [set x | r < onorm x]) `\` target r)=0%E.
Proof.
move=> dim Q0 affine high.
have LM := euclidean_lebesgue_is_measure R k.
apply: (measure_null_subset LM _ (measure_null_union LM affine high))=> x [[Ax above] off].
case: (pselect (exists b F, model_data x b F))=> models; last by left; split.
right; split; last exact off.
split; first exact Ax.
have [b [F [model [at_base actual]]]] := models.
have bound := @mk2_9_4_comparison_barycentre_derivative_bound R k l Q A f x b F (Dg x)
  dim Q0 model at_base actual.
have slope0 : 0 <= slope b F := fine_ge0 (andP (menne_affine_metric_slope_hilbert_upper b F (0:E k))).1.
have root1 : (1:R) <= Num.sqrt (Q%:R:R) by rewrite -[leLHS]sqrtr1 ler_sqrt ?ler01 ?ler1n.
have inverse1 : (Num.sqrt (Q%:R:R))^-1 <= 1.
  by rewrite invf_le1 ?(lt_le_trans ltr01 root1).
have coefficient : (Num.sqrt (Q%:R:R))^-1*slope b F <= slope b F.
  by have h := ler_wpM2r slope0 inverse1; rewrite mul1r in h.
have slope_bound : onorm x <= slope b F.
  apply: (@hom_operator_norm_least R (E k) (E l) _ _ (IP k) (IP l) k _ (@coordinate_basisP R k) _ _ slope0).
  move=> v; exact: le_trans (bound v) (ler_wpM2r (inner_norm_nonnegative (IP k) _) coefficient).
by exists b,F; split; last exact: lt_le_trans above slope_bound.
Qed.

End DecayComparisonBarycentreSuperlevels.
