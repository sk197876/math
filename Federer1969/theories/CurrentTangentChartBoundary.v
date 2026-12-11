(** Federer (1969), 4.3.16, pp. 456–457. Uniform convergence on
    a fixed cut keeps the boundary segments out of the target test
    region when the differential has a positive lower bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP InnerNorm InnerNormInequalities.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentChartBoundary.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).

(** Source for [current_tangent_chart_segment_avoids]: the p. 457
    boundary-avoidance argument for the affine homotopy in 4.3.16. *)
Lemma current_tangent_chart_segment_avoids (W : set X) (A B : X)
    (s e t : R) :
  (forall y, W y -> N y < s) -> s + e <= N A -> N (B - A) <= e ->
  0 <= t <= 1 -> ~ W ((1 - t) *: A + t *: B).
Proof.
move=> hW hA hB /andP [ht ht1] hY.
pose Y := (1 - t) *: A + t *: B.
have eY : Y - A = t *: (B - A).
  rewrite /Y scalerBl scale1r scalerBr [(A - t *: A) + t *: B]addrAC.
  by rewrite -[A + t *: B - t *: A]addrA addrAC subrr add0r.
have hTY : N (Y - A) <= e.
  rewrite eY inner_normZ (ger0_norm ht).
  apply: le_trans (ler_wpM2r (inner_norm_nonnegative _ _) ht1) _.
  by rewrite mul1r.
have hTriangle := @inner_norm_triangle R X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) Y (A - Y).
rewrite addrC subrK -[A - Y]opprB inner_normN in hTriangle.
have hStrict := hW Y hY.
lra.
Qed.
End CurrentTangentChartBoundary.
