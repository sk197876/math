(** Allard (1972), 4.2 and 5.1(1), pp. 435 and 445.
    Multiplying a variation field by a scalar cutoff
    gives the original projected divergence times
    the cutoff and a rank-one term involving its
    differential. This supplies the localisation
    of the radial calculation to an open domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  InnerMetric InnerNorm InnerProductUP Hom HomInner HomInnerCoordinates Bilinear
  NormDifferentialScalarProduct NormHigherCurveDerivativeUP.
From Allard Require Import AllardGrassmann AllardHomInnerProduct AllardOrthogonalProjectors
  AllardFirstVariation AllardFirstVariationFunctional.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FirstVariationScalarProduct.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pair := (hom_inner P P (@coordinate_basisP R n)).
Local Notation hPair := (hom_inner_productP P P (@coordinate_basisP R n)).
Local Notation divergence := (@simplified_first_variation_integrand R n k).
Variables (chi : X -> R^o) (g : X -> E).
Variables (Dchi : X -> Hom E R^o) (Dg : X -> Hom E E).

Theorem allard_first_variation_scalar_product_integrand (z : GB) :
  divergence (fun x => scalar_vector_product_linear_term (chi x) (g x) (Dchi x) (Dg x)) z =
    chi z.1 * divergence Dg z + Dchi z.1 ((set_val z.2 : Hom E E) (g z.1)).
Proof.
pose S := (set_val z.2 : Hom E E).
change (pair (scalar_vector_product_linear_term (chi z.1) (g z.1) (Dchi z.1) (Dg z.1)) S =
  chi z.1 * pair (Dg z.1) S + Dchi z.1 (S (g z.1))).
have rank : hom_comp (scalar_coefficient_linear_map (g z.1)) (Dchi z.1) = rank_one_map (Dchi z.1) (g z.1).
  by apply: hom_ext=> v; rewrite hom_compE rank_one_mapE.
rewrite /scalar_vector_product_linear_term rank (bilDl (inner_bilinear hPair))
  (bilZl (inner_bilinear hPair)) (allard_2_3_4 (projection_grassmannP z.2)).
by rewrite addrC.
Qed.

End FirstVariationScalarProduct.
