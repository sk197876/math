(** Kolasiński, orthogonal coordinates used in 9.2 and 10.13.
    Choose orthogonal frames for a plane and its orthogonal
    complement, then take their adjoints as the coordinate maps. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates GrassmannSubspaces ModuleQuotient SubspaceCarrier GrassmannHomogeneousSpace OrthogonalMaps AdjointUP
  EuclideanRectangularAdjoint.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardOrthogonalProjectors
  AllardOrthogonalComplement.
From MK2 Require Import Section8LemmaSetting.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonAdaptedProjections.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation B d := (@euclidean_inner_product R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Variable S : projection_grassmann R n m.
Local Notation P := (set_val S : Hom (E n) (E n)).
Local Notation Q := (orthogonal_projector_perp P).

Theorem mk2_adapted_projection_pair_exists :
  exists (p : Hom (E n) (E m)) (q : Hom (E n) (E l)), mk2_8_2_projections S p q.
Proof.
have P_ortho := projection_grassmannP S.
have dim : (m <= n)%N by rewrite leq_addr.
have Q_ortho : is_orthogonal_projector (IP n) (@coordinate_basisP R n) l Q.
  by have h := @allard_2_3_perp R n m P dim P_ortho; rewrite addKn in h.
have [f [f_ortho f_image]] := @grassmann_orthogonal_frame R (E m) (E n) (B m) (B n)
  (IP m) (IP n) m (@coordinate_basis R m) (@coordinate_basisP R m) (orthogonal_projector_image P_ortho).
have [g [g_ortho g_image]] := @grassmann_orthogonal_frame R (E l) (E n) (B l) (B n)
  (IP l) (IP n) l (@coordinate_basis R l) (@coordinate_basisP R l) (orthogonal_projector_image Q_ortho).
pose j := hom_of_linear f.
pose i := hom_of_linear g.
exists (euclidean_rectangular_adjoint j), (euclidean_rectangular_adjoint i), j, i.
split.
- split.
  + by move=> x y; rewrite !hom_as_linearE !hom_of_linearE; exact: f_ortho.
  by move=> x z; rewrite !hom_as_linearE euclidean_rectangular_adjoint_pairing.
- split.
  + by move=> x y; rewrite !hom_as_linearE !hom_of_linearE; exact: g_ortho.
  by move=> x z; rewrite !hom_as_linearE euclidean_rectangular_adjoint_pairing.
- move=> z.
  have on_plane : P z = z <-> (grassmann_val (orthogonal_projector_image P_ortho) : set (E n)) z.
    rewrite orthogonal_projector_imageE; split; first by move=> fixed; exists z.
    move=> [x image_x]; rewrite -image_x.
    exact (orthogonal_projector_idempotent P_ortho x).
  rewrite on_plane f_image; split.
  + by move=> [x <-]; exists x; last rewrite hom_of_linearE.
  by move=> [x _ <-]; exists x; rewrite hom_of_linearE.
- move=> z.
  have kernel : P z = 0 <-> Q z = z.
    rewrite orthogonal_projector_perpE; split; first by move=> ->; rewrite subr0.
    move=> same; apply: (subrI z).
    by rewrite same subr0.
  have on_plane : Q z = z <-> (grassmann_val (orthogonal_projector_image Q_ortho) : set (E n)) z.
    rewrite orthogonal_projector_imageE; split; first by move=> fixed; exists z.
    move=> [x image_x]; rewrite -image_x.
    exact (orthogonal_projector_idempotent Q_ortho x).
  rewrite kernel on_plane g_image; split.
  + by move=> [x <-]; exists x; last rewrite hom_of_linearE.
  by move=> [x _ <-]; exists x; rewrite hom_of_linearE.
Qed.

End ComparisonAdaptedProjections.
