(** Federer (1969), 4.1.29, p. 387: the regular scalar level has
    a neighbourhood retraction by 3.1.20, pp. 232–233. The existing
    finite inner-product formulation of the regular-level theorem
    uses orthonormal ambient coordinates. This supporting transport
    returns the retraction in that same original ambient space. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations RealNormUP
  EuclideanInnerProduct InnerProductUP InnerNorm HilbertFormCompactness
  NormMetric NormDifferentialUP NormBoundedLinearTopology NormRegularity
  NormRegularityLinearMaps FiniteInnerChartUP FiniteInnerSubmanifoldUP
  RetractionUP SubmanifoldNeighbourhoodRetraction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [finite_inner_submanifold_neighbourhood_retraction]:
    the application of 3.1.20 in the separation proof of 4.1.29,
    p. 387, transported through the actual isometric coordinates of
    3.2.28, pp. 263–267. The given class, the full submanifold and
    both actual retraction laws are preserved, including class zero
    and zero ambient dimension. *)
Theorem finite_inner_submanifold_neighbourhood_retraction (R : realType)
    (X : lmodType R) (B : X -> X -> R) (hB : is_inner_product B)
    mu k (S : set X) :
  is_inner_submanifold B mu k S ->
  exists (A : set X) (f : X -> X),
    @open [the topologicalType of real_norm_metric_space
      (inner_norm_real_norm hB)] A /\
    is_norm_class_retraction (inner_norm_real_norm hB) A S f k.
Proof.
move=> [n [e [p [hChart hManifold]]]].
pose Y := R_n R n.
pose NX := inner_norm hB.
pose NY := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm hB.
pose hNY := inner_norm_real_norm (@euclidean_inner_productP R n).
have [A0 [f0 [hOpen0 hRetraction]]] :=
  @submanifold_neighbourhood_retraction R n mu k (p @` S) hManifold.
have hP : norm_bounded_linear NX NY p.
  exists 1; split; first exact: ler01.
  move=> x; change (inner_norm (@euclidean_inner_productP R n) (p x) <= 1 * inner_norm hB x).
  by rewrite (finite_inner_chart_inverse_norm hB hChart) mul1r.
have hE : norm_bounded_linear NY NX e.
  exists 1; split; first exact: ler01.
  move=> y; change (inner_norm hB (e y) <= 1 * inner_norm (@euclidean_inner_productP R n) y).
  by rewrite (finite_inner_chart_norm hB hChart) mul1r.
pose A : set X := fun x => A0 (p x).
pose f : X -> X := fun x => e (f0 (p x)).
have hPre := @norm_class_precompose_linear R X Y Y NX NY NY
  hNX hNY hNY A0 f0 p k hP
  (@norm_retraction_class R Y NY hNY A0 (p @` S) f0 k hRetraction).
have hClass := @norm_class_postcompose_linear R X Y X NX NY NX
  hNX hNY hNX A (fun x => f0 (p x)) e k hE hPre.
have hContinuous := @norm_bounded_linear_continuous R X Y NX NY hNX hNY p hP.
exists A, f; split.
- exact: ((@continuousP (real_norm_metric_space hNX)
    (real_norm_metric_space hNY) (fun x => p x)).1 hContinuous A0 hOpen0).
- constructor.
  + exact: hClass.
  + move=> x hx.
    have hImage : (p @` S) (p x) by exists x.
    exact: (@norm_retraction_subset R Y NY hNY A0 (p @` S) f0 k
      hRetraction (p x) hImage).
  + move=> x hx.
    have [y hy hValue] := @norm_retraction_range R Y NY hNY
      A0 (p @` S) f0 k hRetraction (p x) hx.
    change (S (e (f0 (p x)))).
    rewrite -hValue (finite_inner_chart_right_inverse hChart); exact: hy.
  + move=> x hx.
    have hImage : (p @` S) (p x) by exists x.
    change (e (f0 (p x)) = x).
    rewrite (@norm_retraction_fixed R Y NY hNY A0 (p @` S) f0 k
      hRetraction (p x) hImage).
    exact: (finite_inner_chart_right_inverse hChart x).
Qed.
