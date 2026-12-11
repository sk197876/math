(** Federer (1969), 5.4.12, p. 634. Normal coordinates from the last
    members of an orthonormal basis adapted to the reference plane. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp reals.
From Federer Require Import TensorUP Hom Bilinear BilinearFiniteCoordinates
  ModuleQuotient GrassmannSubspaces GrassmannAbbreviations
  GrassmannHomogeneousSpace FiniteCoordinates LinearBasis Annihilator FinitePrefixes
  FiniteSpans FiniteSpanSpace OrthonormalFamilies OrthonormalFrameMap
  OrthonormalParseval OrdinalCoordinateTail OrdinalCoordinateTailSum
  OrthogonalMaps EuclideanInnerProduct InnerProductUP.
From Federer Require Import SubmanifoldCartanReferencePlane.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section CartanNormalCoordinates.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R (n - m)).
Local Notation B := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation C := (@euclidean_inner_product R (n - m)).
Local Notation hbY := (@coordinate_basisP R (n - m)).
Local Notation eps := (@coordinate_basis R (n - m)).

(** Source for [submanifold_cartan_reference_normal_coordinates]:
    Federer 5.4.12, p. 634, the last n-m fields of a Cartan frame
    are the orthonormal normal fields. Supporting construction for
    the constant reference plane. By extending its orthonormal basis,
    the last basis vectors give an isometry onto its perpendicular
    complement. This supplies the coordinate dimension in MK2 3.2. *)
Theorem submanifold_cartan_reference_normal_coordinates (Z : G X m) :
  (m <= n)%N /\ exists E : Hom Y X,
    is_orthogonal_map C B (hom_as_linear E) /\
    forall v, (forall w, grassmann_val Z w -> B v w = 0) <->
      exists y, E y = v.
Proof.
have [hmn [e [he [heO hZ]]]] := submanifold_cartan_reference_basis Z.
pose idx := ordinal_coordinate_tail_index hmn.
pose d (j : 'I_(n - m)) : X := e (idx j).
have hd : orthonormal_family B d.
  move=> i j; rewrite /d heO.
  by rewrite (inj_eq (@ordinal_coordinate_tail_injective n m hmn)).
have hcross (i : 'I_m) j : B (d j) (e (widen_ord hmn i)) = 0.
  rewrite /d heO; case: eqP=> // hij.
  have heq : (m + j)%N = i := congr1 (fun t : 'I_n => (t : nat)) hij.
  by have := ltn_ord i; rewrite -heq ltnNge leq_addr.
have hpZ i : grassmann_val Z (e (widen_ord hmn i)).
  apply/(hZ _); exact: (finite_span_generator (family_prefix hmn e) i).
have [f [hf hfE]] := orthonormal_frame_map_exists hB hd.
have hframe : (fun i => f (eps i)) = d := funext hfE.
split=> //; exists (hom_of_linear f); split; first exact hf.
move=> v.
change ((forall w, grassmann_val Z w -> B v w = 0) <-> exists y, f y = v).
rewrite (orthogonal_injection_image_span hbY f) hframe; split.
- move=> hperp.
  exists (fun j => B v (d j)).
  rewrite {1}(basis_vector_expansion he v).
  rewrite (ordinal_coordinate_tail_sum hmn); first last.
    move=> i hi.
    have -> : i = widen_ord hmn (Ordinal hi) by apply: val_inj.
    rewrite (orthonormal_basis_inner_coordinate hB heO he).
    by rewrite (hperp _ (hpZ (Ordinal hi))) scale0r.
  apply: eq_bigr=> j _.
  by rewrite (orthonormal_basis_inner_coordinate hB heO he).
move=> [c ->] w /(hZ w) [a ->].
rewrite (bilinear_finite_expansion (inner_bilinear hB)).
apply: big1=> j _; apply: big1=> i _.
by rewrite /family_prefix hcross mulr0.
Qed.
End CartanNormalCoordinates.
