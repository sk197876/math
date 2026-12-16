(** MK2, proof of Theorem 10.8, eq:finite:full-dimension.
    A full-dimensional tangent projector is the identity.
    For a scalar test multiplied by a fixed vector, its
    projected divergence is the directional derivative. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals topology subtype_topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerProductUP Bilinear.
From Allard Require Import AllardOrthogonalProjectors AllardOrthogonalComplement
  AllardGrassmann AllardHomInnerProduct AllardFirstVariation AllardFirstVariationFunctional.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FullDimensionalVariation.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation b := (@coordinate_basisP R n).
Local Notation G := (projection_grassmann R n n).

Lemma mk2_10_8_full_projector_fix (T : G) : forall x : E, (set_val T : Hom E E) x = x.
Proof.
pose S := (set_val T : Hom E E).
have projector := projection_grassmannP T.
have complement := orthogonal_projector_perp_is_orthogonal_projector (leqnn n) projector.
rewrite subnn in complement.
have [e [_ frame]] := (orthogonal_projector_frame P b 0%N (orthogonal_projector_perp S)).1 complement.
move=> x.
have z : orthogonal_projector_perp S x = 0.
  by rewrite frame frame_projectorE big_ord0.
have at_x := orthogonal_projector_perp_decomposition S x.
by rewrite z addr0 in at_x; exact: esym at_x.
Qed.

Theorem mk2_10_8_full_directional_divergence (a : E -> Hom E R^o) (v : E)
    (z : grassmann_bundle R n n) :
  simplified_first_variation_integrand (fun x => rank_one_map (a x) v) z = a z.1 v.
Proof.
rewrite /simplified_first_variation_integrand (allard_2_3_4 (projection_grassmannP z.2)).
by rewrite mk2_10_8_full_projector_fix.
Qed.

End FullDimensionalVariation.
