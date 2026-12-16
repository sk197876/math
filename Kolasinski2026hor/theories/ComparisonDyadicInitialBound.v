(** Kolasiński, Lemma 10.13(1). The initial comparison differential
    is bounded on the closed quarter ball by compactness. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm HilbertFormCompactness
  FiniteCoordinates RealNormUP RealMetricBackground NormMetric NormMetricContinuity NormClassOneUP NormClassZeroTopology
  FiniteNormMetricCompactness CompactRelativeMaximum CoveringFamilyUP MetricClosedBalls.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDyadicInitialBound.
Variables (R : realType) (m : nat) (Y : lmodType R).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation E := (R_n R m).
Local Notation X := (inner_metric_space IP).
Variables (NY : Y -> R) (hNY : is_real_norm NY) (D : E -> Y) (r : R).
Local Notation U := (@metric_open_ball R X (0:X) (2*r)).
Local Notation K := ([set x : real_norm_metric_space hN | N x <= r/4]).

Theorem mk2_10_13_comparison_initial_differential_bound :
  0 < r -> norm_class_zero N NY U D -> exists B, 0 <= B /\ forall x, N x <= r/4 -> NY (D x) <= B.
Proof.
move=> r0 continuous_D.
have K_inside : K `<=` U.
  move=> x near; rewrite /metric_open_ball /mkset inner_metric_distanceE sub0r inner_normN.
  have quarter : r/4 <= r.
    rewrite ler_pdivrMr ?ltr0n //.
    have h := ler_wpM2l (ltW r0) (ltac:(by rewrite ler1n) : (1:R) <= 4).
    by rewrite mulr1 in h.
  have larger : r < 2*r by rewrite mulr_natl mulr2n ltrDl.
  exact: le_lt_trans (le_trans near quarter) larger.
have K0 : K 0 by rewrite /mkset inner_norm0 divr_ge0 ?ltW ?ler0n.
have nonempty : K !=set0 by exists 0.
have compact_K := @finite_norm_metric_ball_compact R E N hN m _ (@coordinate_basisP R m) (r/4).
have continuous_norm : {within K, continuous (fun x : real_norm_metric_space hN => (NY (D x) : R^o))}.
  apply: continuous_in_subspaceT=> x /asboolP Kx.
  apply: (@continuous_comp [the topologicalType of real_norm_metric_space hN]
    [the topologicalType of real_norm_metric_space hNY] [the topologicalType of R^o]
    (fun z => (D z : real_norm_metric_space hNY)) (fun z => (NY z : R^o)) x).
  - exact: (@norm_class_zero_continuous_at R E Y N NY hN hNY U D x continuous_D (K_inside x Kx)).
  exact: (@real_norm_metric_norm_continuous R Y NY hNY (D x)).
have [x [Kx maximum]] := continuous_compact_relative_maximum nonempty compact_K continuous_norm.
exists (NY (D x)); split; first exact: (real_seminorm_nonnegative hNY.1 (D x)).
move=> y Ky; exact: (maximum y Ky).
Qed.

End ComparisonDyadicInitialBound.
