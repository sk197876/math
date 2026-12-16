(** Menne (2012), Lemmas 7.6 and 7.8, pp. 41–42.
    A compact test of the ball with bounded gradient also has a
    bounded value. This controls the value error in the Dirichlet
    approximation after contraction and regularisation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateMetric
  EuclideanHomInnerCharts EuclideanHomCompositionBound EuclideanLebesgueDimensions FiniteCoordinates
  InnerNorm InnerNormInequalities InnerMetric InnerNormedTopology InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormDifferentialConvexBound InnerConvex Hom HomOperatorNorm HomSpaceTopology
  CurrentMapDifferential EllipticSystemForms EllipticTestExtension.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AdjointTestValueBound.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation E := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation d S f := (@current_map_differential R m k S f).
Variables (a : X) (r M : R).
Local Notation U := [set x : E | NX (x-a)<r].
Variable theta : X -> Y.

Theorem menne_7_8_ball_test_value_bound :
  0 < r -> 0 <= M -> is_elliptic_system_test U theta ->
  (forall x, U x -> NH (d U theta x) <= M) ->
  forall x, NY (theta x) <= M*(3*r).
Proof.
move=> hr hM hTest hD.
have [hOn hOff] := @elliptic_test_restricted_gradient R m k U theta hTest.
have hDiff := @elliptic_test_whole_extension R m k U theta hTest.
have hGlobal x : NH (d setT theta x) <= M.
  case: (pselect (U x))=> hx; first by rewrite hOn //; exact: hD.
  by rewrite hOff // inner_norm0.
have hSlope x (_ : (setT : set X) x) :
    exists L, has_norm_differential NX NY setT theta x L /\ forall v, NY (L v) <= M*NX v.
  exists (d setT theta x); split.
  - exact: (@current_map_differential_actual R m k setT theta hDiff.1 x Logic.I).
  move=> v.
  have hOp := @hom_operator_norm_bound R X Y _ _ hX hY m (@coordinate_basis R m)
    (@coordinate_basisP R m) (d setT theta x) v.
  apply: le_trans hOp _.
  exact: (@ler_wpM2r R _ (inner_norm_nonnegative hX v) _ _
    (le_trans (@euclidean_operator_le_hilbert_norm R m k (d setT theta x)) (hGlobal x))).
have hL := @norm_differential_convex_bound R X Y NX NY GX GY setT setT theta M
  (fun _ _ _ _ _ _ _ => Logic.I) hM hSlope.
pose y := a+(2*r)*:(@coordinate_basis R m ord0).
have hy : NX (y-a) = 2*r.
  rewrite /y [a+_]addrC addrK inner_normZ euclidean_coordinate_unit_norm mulr1.
  by rewrite ger0_norm ?mulr_ge0 ?ler0n ?ltW.
have hyU : ~ U y.
  move=> h; have h0 : NX (y-a)<r := h.
  have e2 : 2*r=r+r by ring.
  have h2 : r < 2*r by rewrite e2 ltrDl.
  rewrite hy in h0.
  by move: (lt_trans h2 h0); rewrite ltxx.
have [K [_ [hKU hKoff]]] := hTest.2.
have hy0 := hKoff y (fun h => hyU (@hKU y h)).
move=> x; case: (pselect (U x))=> hx.
- have hN := hL x y Logic.I Logic.I.
  rewrite hy0 subr0 in hN.
  have e0 : x-y=(x-a)-(y-a) by rewrite opprB addrA subrK.
  apply: le_trans hN (@ler_wpM2l R M hM _ _ _).
  rewrite e0.
  apply: le_trans (inner_norm_triangle hX (x-a) (-(y-a))) _.
  rewrite inner_normN hy.
  have eR : 3*r=r+2*r by ring.
  rewrite eR; exact: lerD (ltW hx) (lexx _).
rewrite (hKoff x (fun h => hx (@hKU x h))) inner_norm0.
exact: mulr_ge0 hM (mulr_ge0 (ler0n R 3) (ltW hr)).
Qed.
End AdjointTestValueBound.
