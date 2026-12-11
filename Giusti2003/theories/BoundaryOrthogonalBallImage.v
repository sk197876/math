(** Giusti (2003), section 8.5 and Theorem 10.3. Orthogonal
    coordinates preserve the ball about the origin. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanOrthogonalAdjointInverse
  EuclideanRectangularAdjoint OrthogonalMaps InnerMetric InnerNorm InnerNormedTopology Hom.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryOrthogonalBallImage.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation dot := (@euclidean_inner_product R m).
Variable Q : Hom X X.
Hypothesis hQ : is_orthogonal_map dot dot (hom_as_linear Q).
Variable r : R.
Local Notation B := [set x : E | `|x| < r].
Local Notation inv := (euclidean_rectangular_adjoint Q).

Lemma giusti_10_3_orthogonal_ball_equiv x :
  B (Q x) <-> B x.
Proof.
have hN : NX (Q x) = NX x :=
  @orthogonal_map_norm R X X dot dot hX hX (hom_as_linear Q) hQ x.
by change ((is_true (`|Q x : E| < r)) <-> (is_true (`|x:E| < r)));
  rewrite !inner_norm_topologyE hN.
Qed.

Lemma giusti_10_3_orthogonal_ball_preimage :
  [set x : E | B (Q x)] = B.
Proof.
apply/seteqP; split=> x; [exact: (giusti_10_3_orthogonal_ball_equiv x).1
  | exact: (giusti_10_3_orthogonal_ball_equiv x).2].
Qed.

Lemma giusti_10_3_orthogonal_ball_image :
  (Q : E -> E) @` B = B.
Proof.
apply/seteqP; split=> x.
- by move=> [y hy <-]; exact: (giusti_10_3_orthogonal_ball_equiv y).2 hy.
move=> hx; exists (inv x); last exact: (@euclidean_orthogonal_adjoint_cancel_reverse R m Q hQ x).
apply: (giusti_10_3_orthogonal_ball_equiv (inv x)).1.
by rewrite (@euclidean_orthogonal_adjoint_cancel_reverse R m Q hQ).
Qed.
End BoundaryOrthogonalBallImage.
