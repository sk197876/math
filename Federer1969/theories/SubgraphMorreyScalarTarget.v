(** Federer (1969), 4.5.15, p. 510. Identify the
    scalar smooth regularisation and its gradient
    with the one-coordinate Euclidean target used
    in the preceding Sobolev estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals finmap.
From Federer Require Import Hom LinearGroupTopology RealNormUP NormDifferentialUP NormRegularity NormRegularityLinearMaps
  NormClassOneUP NormClassOneLinearPostcompose GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerProductUP HilbertFormCompactness FiniteCoordinates CoordinateProjection Bilinear EuclideanRectangularAdjoint
  EuclideanOneCoordinate EuclideanOneNormDifferential ScalarEuclideanDifferentialTarget.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_morrey_scalar_target_gradient]:
    the Euclidean scalar gradient used in Federer
    4.5.15, p. 510. The adjoint characterization
    of 1.7.4, p. 30, reads each of its coordinates
    as a partial derivative. *)
Lemma subgraph_morrey_scalar_target_gradient (R : realType) n (L : Hom (R_n R n) R^o) :
  @euclidean_rectangular_adjoint R n 1 (scalar_euclidean_target_hom L) (@coordinate_basis R 1 ord0) =
    ([ffun i => L (@coordinate_basis R n i)] : R_n R n).
Proof.
apply/ffunP=> i.
have h := @euclidean_rectangular_adjoint_pairing R n 1 (scalar_euclidean_target_hom L)
  (@coordinate_basis R n i) (@coordinate_basis R 1 ord0).
rewrite (inner_symmetric (@euclidean_inner_productP R n)) !euclidean_inner_basis in h.
change
  (@euclidean_rectangular_adjoint R n 1 (scalar_euclidean_target_hom L)
    (@coordinate_basis R 1 ord0) i = (euclidean_one_embed (L (@coordinate_basis R n i))) ord0)
  in h.
by rewrite ffunE h /euclidean_one_embed ffunE.
Qed.

(** Source for [subgraph_morrey_scalar_target_regular]:
    the smooth scalar regularisation on p. 488
    in Federer 4.5.9, with its one-coordinate
    differential as in 3.2.13, p. 250. *)
Lemma subgraph_morrey_scalar_target_regular (R : realType) (X : lmodType R)
    (N : X -> R) (hN : is_real_norm N) (U : set X) (u : X -> R) (L : X -> Hom X R^o) :
  norm_class_all_orders hN (@scalar_absolute_value_norm R) U u ->
  is_norm_class_one_field N (fun t : R^o => `|t|) U u L ->
  norm_class_all_orders hN (inner_norm_real_norm (@euclidean_inner_productP R 1))
    U (fun x => euclidean_one_embed (u x)) /\
  is_norm_class_one_field N (inner_norm (@euclidean_inner_productP R 1)) U
    (fun x => euclidean_one_embed (u x)) (fun x => scalar_euclidean_target_hom (L x)).
Proof.
move=> hSmooth hDiff.
pose E := @scalar_euclidean_target_hom R R^o (@hom_identity R R^o).
have hE : norm_bounded_linear (fun t : R^o => `|t|)
    (inner_norm (@euclidean_inner_productP R 1)) E.
  exists 1; split; first exact: ler01.
  move=> t; rewrite euclidean_one_norm_coordinate mul1r.
  change (`|euclidean_one_embed t ord0| <= `|t|).
  by rewrite /euclidean_one_embed ffunE.
split.
- move=> m.
  exact: (@norm_class_postcompose_linear R X R^o (R_n R 1) N
    (fun t : R^o => `|t|) (inner_norm (@euclidean_inner_productP R 1)) hN
    (@scalar_absolute_value_norm R) (inner_norm_real_norm (@euclidean_inner_productP R 1))
    U u E m hE (hSmooth m)).
- have h := @norm_class_one_linear_postcompose R X R^o (R_n R 1) N
    (fun t : R^o => `|t|) (inner_norm (@euclidean_inner_productP R 1)) hN
    (inner_norm_real_norm (@euclidean_inner_productP R 1)) U u L E hDiff hE.
  have eL : (fun x => hom_comp E (L x)) = (fun x => scalar_euclidean_target_hom (L x)).
    by apply: funext=> x; apply: hom_ext=> v; rewrite hom_compE.
  by rewrite eL in h.
Qed.
