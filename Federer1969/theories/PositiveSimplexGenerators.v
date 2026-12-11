(** Federer (1969), 4.1.28, p. 385:
    signs in a positive-dimensional integral polyhedral
    chain are absorbed into the orientations of its
    simplexes. Reuse the proved first-vertex transposition
    of 4.1.11, p. 366; the full original
    vertex hull remains inside the prescribed compact set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentOpenRestriction SmoothCompactSet
  ConvexHull OrientedSimplexCurrentSealed OrientedSimplexSignedVertex
  PolyhedralCurrentGenerators.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [positive_polyhedral_generator_opposite]: negative
    coefficients can be absorbed by reversing a genuine
    positive-dimensional simplex, in the first implication
    of 4.1.28, p. 385. No vertex distinctness,
    positive mass or convexity of the containing K
    is assumed. The hypothesis m>0 is essential. *)
Theorem positive_polyhedral_generator_opposite
    (R : realType) (h2 : (1+1:R)!=0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K : smooth_compact_set
      (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (P : @current_space R h2 n U hU m) :
  (0<m)%N -> @polyhedral_simplex_generators R h2 n m U hU K P ->
  @polyhedral_simplex_generators R h2 n m U hU K (-P).
Proof.
case: m K P=> [|j] K P hM; first by move: hM; rewrite ltn0.
move=> [v [hHull hValue]].
pose X := R_n R n.
pose Full := fun _ : X => True.
pose hFull := fun (x : X) (_ : True) =>
  norm_full_domain_interior (inner_norm (@euclidean_inner_productP R n)) x.
have [w [hSigned hVertices]] := @oriented_simplex_signed_vertices R h2 n j v 1%N.
rewrite expr1 scaleN1r in hSigned.
have hHullW : @polyhedral_simplex_vertex_hull R n j.+1 w `<=`
    smooth_compact_carrier K.
  apply: (subset_trans _ hHull).
  apply: (@convex_hull_least R X [set x | exists i, w i=x]
    (@polyhedral_simplex_vertex_hull R n j.+1 v)).
  - move=> x [i hi].
    have [r hSame] := @hVertices i.
    apply: (@convex_hull_includes R X [set y | exists k, v k=y]).
    exists r; exact: (eq_trans (esym hSame) hi).
  - exact: (@convex_hull_convex R X [set x | exists i, v i=x]).
pose Restrict := @current_open_restriction R h2 n j.+1 U Full hU hFull
  (fun _ _ => Logic.I).
have hRestrictNeg (S : @current_space R h2 n Full hFull j.+1) :
    Restrict (-S)= -Restrict S.
  have h := linZ (hom_linear Restrict) (-1:R) S.
  rewrite !scaleN1r in h; exact h.
have hOpposite := congr1
  (fun S : @current_space R h2 n Full hFull j.+1 => Restrict S) hSigned.
rewrite hRestrictNeg in hOpposite.
change (@open_oriented_simplex_current R h2 n j.+1 U hU w =
  -@open_oriented_simplex_current R h2 n j.+1 U hU v) in hOpposite.
exists w; split; first exact: hHullW.
exact: (eq_trans hOpposite
  (congr1 (fun S : @current_space R h2 n U hU j.+1 => -S) hValue)).
Qed.
