(** Kolasiński, Corollary 9.4, eq:DgDh:derivatives. Compare the
    two operator norms to the approximate affine slope, then transfer
    the superlevel inclusion to the maximum of the two norms. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  FiniteCoordinates EuclideanHomOperator HomSpaceTopology ScalarInnerProduct ApproximateDifferentialUP
  EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP MeasureAlmostBasic.
From Menne2010 Require Import MultiplePoints MatchingMetric AffineMultiplePoints AffineMetricSlope.
From Menne2012 Require Import MultiplePointAverage.
From MK2 Require Import ComparisonDerivativeTilt.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDerivativeSuperlevels.
Variables (R : realType) (k l Q : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation MP := (menne_multiple_point_space (X l) Q).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation abs := (fun x : R^o => `|x|).
Variables (A : set (X k)) (f : X k -> MP).
Local Notation g := (@menne_multiple_point_average R l Q \o f).
Local Notation h := (fun x : E k => menne_matching_distance (f x) (menne_repeated_point Q (0:X l))).
Variables (Dg : X k -> Hom (E k) (E l)) (Dh : X k -> Hom (E k) R^o).
Local Notation scalar D := (hom_operator_norm (IP k) (scalar_inner_productP R) (@coordinate_basisP R k) D).
Local Notation norm_g x := (@euclidean_operator_norm R k l (Dg x)).
Local Notation norm_h x := (scalar (Dh x)).
Local Notation slope b F := (fine (menne_affine_metric_slope b F (0:E k))).
Local Notation model b F := (menne_affine_multiple_point b F).

Theorem mk2_9_4_comparison_derivative_superlevels (r : R) (P : set (X k)) :
  (0 < k)%N -> (0 < Q)%N ->
  measure_almost_everywhere_on Leb A [set a |
    exists b F, [ /\ menne_approximate_affine_model A f a (model b F), f a = model b F 0,
      has_approximate_differential (N l) A g a (Dg a) &
      has_approximate_differential abs A h a (Dh a) ]] ->
  Leb ((A `&` [set a | exists b F, menne_approximate_affine_model A f a (model b F) /\ r < slope b F]) `\` P) = 0%E ->
  Leb ((A `&` [set a | r < Num.max (norm_g a) (norm_h a)]) `\` P) = 0%E.
Proof.
move=> k0 Q0 almost_models included_high.
have measure_Leb := euclidean_lebesgue_is_measure R k.
apply: (measure_null_subset measure_Leb _ (measure_null_union measure_Leb almost_models included_high)).
move=> a [[Aa high] missing].
case: (pselect (exists b F, [ /\ menne_approximate_affine_model A f a (model b F), f a = model b F 0,
    has_approximate_differential (N l) A g a (Dg a) & has_approximate_differential abs A h a (Dh a) ]))=> models.
- right; split; last exact missing.
  split; first exact Aa.
  have [b [F [affine value diff_g diff_h]]] := models.
  exists b, F; split; first exact affine.
  have directional := @mk2_9_4_comparison_derivative_bounds R k l Q A f a b F (Dg a) (Dh a)
    k0 Q0 affine value diff_g diff_h.
  have slope0 : 0 <= slope b F := fine_ge0 (andP (menne_affine_metric_slope_hilbert_upper b F (0:E k))).1.
  have q_one : (1:R) <= Q%:R by rewrite ler1n.
  have root_one : 1 <= Num.sqrt (Q%:R : R) by rewrite -[leLHS]sqrtr1 ler_sqrt ?ler01.
  have inv_one : (Num.sqrt (Q%:R : R))^-1 <= 1.
    by rewrite invf_le1 ?(lt_le_trans ltr01 root_one).
  have on_g : norm_g a <= slope b F.
    apply: (@hom_operator_norm_least R (E k) (E l) _ _ (IP k) (IP l) k _ (@coordinate_basisP R k))=> // x.
    have coeff := @ler_wpM2r R (slope b F) slope0 _ _ inv_one.
    rewrite mul1r in coeff.
    exact: le_trans (directional x).1 (@ler_wpM2r R (N k x) (inner_norm_nonnegative (IP k) x) _ _ coeff).
  have on_h : norm_h a <= slope b F.
    apply: (@hom_operator_norm_least R (E k) R^o _ _ (IP k) (scalar_inner_productP R) k _
      (@coordinate_basisP R k))=> // x.
    rewrite scalar_inner_normE.
    exact: (directional x).2.
  have above : r < Num.max (norm_g a) (norm_h a) := high.
  have below : Num.max (norm_g a) (norm_h a) <= slope b F by rewrite ge_max on_g on_h.
  exact: lt_le_trans above below.
by left; split.
Qed.

End ComparisonDerivativeSuperlevels.
