(** Federer (1969), 4.1.31, p.391:
    expose the original whole-space boundary
    straightening as a diffeomorphism of
    the same R^(j+1) used by
    actual currents. The earlier maps
    have source dimension written j+1
    and target dimension written j.+1.
    The sole normalization is the
    existing natural-number identity addn1;
    no new coordinate map is constructed. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import RealNormUP NormDiffeomorphismUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanSubmanifoldUP GaussGreenHalfBoxUP
  GaussGreenBoundaryStraighteningUP GaussGreenBoundaryStraighteningExistence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section BoundarySelfStraightening.
Variable R:realType.
Variable j:nat.

(** Source for [gauss_green_boundary_straightening_maps_exists]: Federer 4.1.31, p. 391.
    The coordinate change sends the chosen boundary point to zero and identifies the boundary in the box with the middle face. *)
Local Lemma gauss_green_boundary_straightening_maps_exists
    (B:set (R_n R (j+1)%N)) b:
  @is_euclidean_submanifold R (j+1)%N j 1%N B -> B b ->
  exists (F:R_n R (j+1)%N->R_n R j.+1)
         (g:R_n R j.+1->R_n R (j+1)%N),
    is_norm_diffeomorphism
      (inner_norm_real_norm (@euclidean_inner_productP R (j+1)%N))
      (inner_norm_real_norm (@euclidean_inner_productP R j.+1))
      (fun _=>True) (fun _=>True) F g 1%N /\
    F b=0 /\ forall y,@gauss_green_unit_cube R j.+1 y ->
      (B (g y)<->@gauss_green_middle_face R j y).
Proof.
move=>hB hb.
have [F [g hMaps]]:=@gauss_green_boundary_straightening_exists R j B b hB hb.
exists F,g;split;first exact:gauss_green_straightening_diffeomorphism hMaps.
split;first exact:gauss_green_straightening_centre hMaps.
exact:gauss_green_straightening_face hMaps.
Qed.

(** Source for [gauss_green_boundary_self_straightening_exists]:
    the actual same-dimensional whole-domain
    diffeomorphism used in 4.1.31,
    p.391. It sends the
    original b to zero and
    retains the original exact face
    equivalence at every point of
    W. Class one and b
    belonging to B are its
    only geometric premises. *)
Theorem gauss_green_boundary_self_straightening_exists
    (B:set (R_n R j.+1)) b:
  @is_euclidean_submanifold R j.+1 j 1%N B -> B b ->
  exists F g:R_n R j.+1->R_n R j.+1,
    is_norm_diffeomorphism
      (inner_norm_real_norm (@euclidean_inner_productP R j.+1))
      (inner_norm_real_norm (@euclidean_inner_productP R j.+1))
      (fun _=>True) (fun _=>True) F g 1%N /\
    F b=0 /\ forall y,@gauss_green_unit_cube R j.+1 y ->
      (B (g y)<->@gauss_green_middle_face R j y).
Proof.
move=>hB hb.
have hMaps:=@gauss_green_boundary_straightening_maps_exists.
rewrite addn1 in hMaps.
exact:(@hMaps B b hB hb).
Qed.
End BoundarySelfStraightening.
