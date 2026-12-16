(** Menne (2010), proof of Lemma 3.11, p. 384. An orthogonal
    change of coordinates takes the comparison plane to a fixed
    plane. In these coordinates the two orthogonal projections
    intertwine with the change of coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  FiniteCoordinates OrthogonalMaps OrthogonalInjectionSpaces Hom.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardProjectionFormula.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section MultilayerPlaneAlignment.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation dot d := (@euclidean_inner_product R d).
Local Notation X := (inner_metric_space (IP n)).

Theorem menne_3_11_orthogonal_plane_alignment (S T : projection_grassmann R n k) :
  exists g : {linear E -> E},
    is_orthogonal_map (dot n) (dot n) g /\
    forall x, g ((set_val S : Hom E E) x) = (set_val T : Hom E E) (g x).
Proof.
have [u [s [_ projector_S orthogonal_s frame_S _]]] := orthogonal_projector_frame_map (projection_grassmannP S).
have [v [t [_ projector_T orthogonal_t frame_T _]]] := orthogonal_projector_frame_map (projection_grassmannP T).
have [g [orthogonal_g align]] := orthogonal_injection_transitive
  (IP k) (IP n) (@coordinate_basisP R k) (@coordinate_basisP R n) orthogonal_s orthogonal_t.
have align_frame i : g (u i) = v i by rewrite -frame_S -frame_T align.
exists g; split=> // x.
rewrite projector_S projector_T !frame_projectorE linear_sum.
apply: eq_bigr=> i _.
by rewrite linearZ -align_frame orthogonal_g.
Qed.

Corollary menne_3_11_alignment_distance (g : {linear E -> E}) :
  is_orthogonal_map (dot n) (dot n) g -> forall x y : X, mdist (g x : X) (g y : X) = mdist x y.
Proof.
move=> orthogonal_g x y; rewrite !inner_metric_distanceE -linearB.
exact: (orthogonal_map_norm (IP n) (IP n) orthogonal_g).
Qed.

End MultilayerPlaneAlignment.
