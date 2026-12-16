(** Kolasiński, Lemma 10.13(1). The actual polynomial from the
    limiting jets is differentiable at the origin and Lipschitz
    on the closed unit ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  HilbertFormCompactness FiniteCoordinates CoveringFamilyUP MetricClosedBalls EuclideanClosedBallCompact
  LipschitzUP NormClassOneUP NormHigherDifferentialUP ContinuousMultilinearSealed NormClassHigherFirst
  NormDifferentialUP FiniteInnerPolynomialSmoothness InnerClassOneCompactLipschitz PolynomialFunctions.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDyadicPolynomialRegularity.
Variables (R : realType) (m l : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation Z j := (@ContinuousMultilinear.space R j (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation ev j := (@ContinuousMultilinear.evaluation R j (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation ZN j := (@ContinuousMultilinear.norm R j (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation hZ j := (@ContinuousMultilinear.laws R j (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation D := (@metric_closed_ball R (X m) (0:X m) 1).

Theorem mk2_10_13_comparison_polynomial_regularity (P : PolynomialFunction (E m) (E l)) :
  (exists DP, has_norm_differential (N m) (N l) setT P 0 DP) /\
  exists L : R, 0 <= L /\ forall x y, N m x <= 1 -> N m y <= 1 ->
    N l (P x-P y) <= L*N m (x-y).
Proof.
have interior x : setT x -> norm_domain_interior (N m) setT x.
  by move=> _; exists 1; split; first exact: ltr01.
have C := @finite_inner_polynomial_smooth R (E m) (E l) _ (IP m) (N l) (hN l)
  m (@coordinate_basis R m) (@coordinate_basisP R m)
  (fun j => Z j) (fun j => ev j) (fun j => ZN j) (fun j => hZ j) setT interior P.
have one := (@norm_class_higher_first R (E m) (E l) (N m) (N l) (hN m) (hN l)
  (fun j => Z j) (fun j => ev j) (fun j => ZN j) (fun j => hZ j) setT P).1 (C 1%N).
split.
  have [DP law] := one.
  by exists (DP 0); exact: (norm_class_one_differential law Logic.I).
have bound := @inner_class_one_compact_lipschitz R (E m) (E l) _ _ (IP m) (IP l)
  setT D P one (subsetT D) (@euclidean_closed_metric_ball_compact R m (0:X m) 1).
have [L [L0 lip]] := bound.
exists L; split; first exact: ltW L0.
have in_D x : N m x <= 1 -> D x.
  by rewrite /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN.
by move=> x y hx hy; have h := lip.2 x y (in_D x hx) (in_D y hy); rewrite !inner_metric_distanceE in h.
Qed.

End ComparisonDyadicPolynomialRegularity.
