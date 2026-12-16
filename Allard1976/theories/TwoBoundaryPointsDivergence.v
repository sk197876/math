(** Allard and Almgren (1976), 3(1), pp. 88–89, in Euclidean
    space. The radial field in the proof has positive tangential
    divergence on every line based away from the boundary line.
    On that line the divergence still detects a transverse tangent. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom HomInner HomInnerCoordinates FiniteCoordinates
  InnerProductUP InnerProductLaws InnerNorm Bilinear OrthonormalFamilies
  HilbertFormCompactness NormDifferentialUP.
From Allard Require Import AllardGrassmann AllardHomInnerProduct AllardOrthogonalProjectors
  AllardOrthogonalComplement.
From Allard1976 Require Import TwoBoundaryPointsCoercivity TwoBoundaryPointsDifferential.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TwoBoundaryPointsDivergence.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm IP).
Local Notation H := (hom_inner IP IP (@coordinate_basisP R n)).
Local Notation G := (projection_grassmann R n 1).

Lemma allard_almgren_3_1_line_divergence (A : Hom E E) (S : G) :
  exists e : E, N e = 1 /\
    (set_val S : Hom E E) e = e /\ H A (set_val S) = dot (A e) e.
Proof.
have [u [orthonormal projector]] := (orthogonal_projector_frame IP (@coordinate_basisP R n) 1 (set_val S)).1
  (projection_grassmannP S).
pose e := u ord0.
have unit_pair : dot e e = 1 by rewrite /e orthonormal eqxx.
have unit_sq : (1:R)^+2 = dot e e by rewrite expr1n unit_pair.
have unit : N e = 1 := @inner_norm_value R E dot IP e 1 ler01 unit_sq.
have projectorE v : (set_val S : Hom E E) v = dot v e *: e.
  by rewrite projector frame_projectorE big_ord1.
exists e; split=> //; split; first by rewrite projectorE unit_pair scale1r.
have [basis [is_basis orthogonal]] := orthonormal_basis_exists_finite IP (@coordinate_basisP R n).
rewrite (hom_inner_orthonormal_sum IP IP (@coordinate_basisP R n) is_basis orthogonal).
under eq_bigr do rewrite projectorE (bilZr (inner_bilinear IP)).
have expansion := orthonormal_expansion IP is_basis orthogonal e.
have linear_expansion : A e = \sum_i dot e (basis i) *: A (basis i).
  rewrite {1}expansion -(hom_as_linearE A) linear_sum.
  by under eq_bigr do rewrite linearZ hom_as_linearE.
rewrite [in RHS]linear_expansion (inner_suml IP).
by apply: eq_bigr=> i _; rewrite (bilZl (inner_bilinear IP)) (inner_symmetric IP (basis i) e).
Qed.

Theorem allard_almgren_3_1_radial_field_divergence (T : G) (D r : R) (a : E) :
  0 <= D -> 0 <= r -> 4*D*r^+2 <= 1/4 ->
  let Q := orthogonal_projector_perp (set_val T : Hom E E) in
  exists F : E -> Hom E E,
    (forall x, has_norm_differential N N setT (allard_almgren_3_1_radial_field Q D a) x (F x)) /\
    forall x (S : G), N (x-a) <= r ->
      exists e : E, N e = 1 /\ (set_val S : Hom E E) e = e /\
        1/2*N (Q e)^+2 + D/4*N (Q (x-a))^+2 <= H (F x) (set_val S).
Proof.
move=> D0 r0 small Q.
have laws := projection_grassmannP T.
have [F [differential value]] := @allard_almgren_3_1_radial_field_differential R n Q D a.
exists F; split=> // x S inside.
have [e [unit [tangent trace]]] := allard_almgren_3_1_line_divergence (F x) S.
have projected : dot (Q e) e = N (Q e)^+2.
  have zero := orthogonal_projector_perp_orthogonal laws e e.
  have identity := orthogonal_projector_perp_decomposition (set_val T : Hom E E) e.
  rewrite (congr1 (dot (Q e)) identity) (bilDr (inner_bilinear IP))
    (inner_symmetric IP (Q e) ((set_val T : Hom E E) e)) zero add0r.
  by rewrite inner_norm_sqr.
exists e; split=> //; split=> //.
rewrite trace value.
exact: (@allard_almgren_3_1_euclidean_coercivity R n Q D r a x e D0 r0 small inside unit projected).
Qed.

End TwoBoundaryPointsDivergence.
