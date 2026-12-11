(** Federer (1969), 4.1.29, p. 387: a regular value of the
    class-n scalar function gives an (n-1)-dimensional class-n
    level manifold, and 3.1.20 supplies its neighbourhood retraction.
    The derivative and ambient coordinates are used only locally
    to prove existence of these actual level data. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerProductUP InnerNorm HilbertFormCompactness
  ScalarInnerProduct RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  NormRegularity LinearBasis HomUnitLineEvaluation FiniteInnerSubmanifoldUP
  FiniteInnerRegularFibre RetractionUP ScalarRegularValue
  InnerSubmanifoldNeighbourhoodRetraction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [scalar_class_dimension_regular_level_retraction]:
    the actual r, V and f chosen in the proof of 4.1.29, p. 387,
    using 3.4.3 and 3.1.20. The full level set lies in V, the
    map fixes every level point, and every value on V belongs to
    that same level. No compactness of the level is assumed. *)
Theorem scalar_class_dimension_regular_level_retraction (R : realType) n
    (psi : R_n R n -> R^o) (a b : R) :
  (0 < n)%N -> a < b ->
  norm_class (inner_norm_real_norm (@euclidean_inner_productP R n))
    (@scalar_absolute_value_norm R) setT psi n ->
  exists (r : R) (V : set (R_n R n)) (f : R_n R n -> R_n R n),
    a < r < b /\
    @open [the topologicalType of real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))] V /\
    is_norm_class_retraction (inner_norm_real_norm
      (@euclidean_inner_productP R n)) V [set x | psi x = r] f n.
Proof.
move=> hN hAB hClass.
have [D [r [hD [hr hOnto]]]] :=
  @scalar_class_dimension_regular_value R n psi a b hN hAB hClass.
have hOne : inner_norm (scalar_inner_productP R) (1 : R^o) = 1.
  by rewrite scalar_inner_normE normr1.
have hSpan (x : R^o) : exists c : R, x = c *: (1 : R^o).
  exists x; change (x = x * 1); by rewrite mulr1.
have hScalarBasis := @unit_spanning_singleton_basis R R^o
  (fun x y : R => x*y) (scalar_inner_productP R) 1 hOne hSpan.
have hLevel := @finite_inner_regular_fibre_submanifold R (R_n R n) R^o
  (@euclidean_inner_product R n) (@euclidean_inner_productP R n)
  (fun t : R^o => `|t|) (@scalar_absolute_value_norm R)
  n (@coordinate_basis R n) (@coordinate_basisP R n)
  1 (fun _ : 'I_1 => (1 : R^o)) hScalarBasis n psi D r
  hN hClass hD hOnto.
have [V [f [hV hRetraction]]] :=
  @finite_inner_submanifold_neighbourhood_retraction R (R_n R n)
    (@euclidean_inner_product R n) (@euclidean_inner_productP R n)
    (n-1)%N n [set x | psi x = r] hLevel.
exists r, V, f; split; first exact: hr.
by split.
Qed.
