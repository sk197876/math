(** Federer (1969), 4.2.25, p. 421, assertion (e), with 3.1.20,
    p. 232, and 4.1.31(2), p. 389: a submanifold B of class 1 of R^n
    is relatively closed in an open neighbourhood A, namely the domain
    of a retraction f of class 1 of A onto B (3.1.20).  Hence, if S
    is a closed subset of Clos B, then S ~ B is closed.  This gives the
    hypothesis "(spt Gamma) ~ B is closed relative to U" of 4.1.31(2)
    for Gamma = Q, when spt Q c Clos B.

    Proof of the first assertion: if x in A ~ B and x in Clos B, then
    e = |f(x) - x| > 0, and continuity of f at x gives y in B with
    |y - x| < e/2 and |y - f(x)| = |f(y) - f(x)| < e/2, a
    contradiction. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology NormOpenDomainLaws InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormClassOneUP NormRegularity RetractionUP EuclideanSubmanifoldUP
  SubmanifoldNeighbourhoodRetraction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IndecomposableSubmanifoldClosure.
Variable R : realType.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable B : set X.

(** Source for [submanifold_closure_retraction]: Federer 3.1.19,
    p. 231, and 3.1.20, p. 232: if f is a retraction of class 1 of A
    onto B, then every point of A in Clos B belongs to B.  Supporting
    lemma for 4.2.25(e), p. 421. *)
Lemma submanifold_closure_retraction (A : set X) (f : X -> X) :
  is_norm_class_retraction hNX A B f 1 ->
  forall x, A x -> @closure XT B x -> B x.
Proof.
move=> hR x hAx hcl; apply/not_notP=> hBx.
have hfx : B (f x) := norm_retraction_range hR hAx.
have hne : f x - x != 0.
  apply/eqP=> h0; apply: hBx.
  by move/eqP: h0; rewrite subr_eq0=> /eqP <-.
pose e := NX (f x - x).
have he : 0 < e by rewrite /e (real_norm_positive hNX.1 hNX.2).
have he2 : 0 < e / 2 by rewrite divr_gt0 // ltr0n.
have [_ hc] := norm_class_continuous (norm_retraction_class hR) hAx.
have [d [hd hball]] := hc (e / 2) he2.
pose r := Order.min d (e / 2).
have hr : 0 < r by rewrite lt_min hd he2.
have hN : nbhs (x : XT) [set y : X | NX (y - x) < r].
  apply/(@norm_domain_interior_neighbourhood R X NX hNX).
  apply: (@norm_open_ball_domain_interior R X NX hNX x r x).
  by rewrite subrr (real_seminorm_zero hNX.1).
have [y [hyB hyN]] := hcl _ hN.
have hAy : A y := norm_retraction_subset hR hyB.
have hfy : f y = y := norm_retraction_fixed hR hyB.
have hxy : x + (y - x) = y by rewrite addrC subrK.
have hyr : NX (y - x) < r := hyN.
have h1 : NX (y - f x) < e / 2.
  have := hball (y - x); rewrite hxy hfy; apply=> //.
  by apply: lt_le_trans hyr _; rewrite ge_min lexx.
have h2 : NX (y - x) < e / 2.
  by apply: lt_le_trans hyr _; rewrite ge_min lexx orbT.
have h3 : e <= NX (y - f x) + NX (y - x).
  rewrite /e (real_seminorm_subtract hNX.1 y (f x)).
  have -> : f x - x = (f x - y) + (y - x) by rewrite addrA subrK.
  exact: (real_seminorm_triangle hNX.1).
have : e < e by apply: le_lt_trans h3 _; rewrite [e in _ < e]splitr ltrD.
by rewrite ltxx.
Qed.

Hypothesis hB : @is_euclidean_submanifold R n m 1 B.

(** Source for [submanifold_closure_difference_closed]: Federer
    4.1.31(2), p. 389, hypothesis "(spt Gamma) ~ B is closed relative
    to U", for a closed set S c Clos B, by 3.1.20, p. 232.  Supporting
    lemma for 4.2.25(e), p. 421. *)
Lemma submanifold_closure_difference_closed (S : set X) :
  @closed XT S -> S `<=` @closure XT B -> @closed XT (S `\` B).
Proof.
move=> hS hSB.
have [A [f [hA hR]]] := @submanifold_neighbourhood_retraction R n m 1 B hB.
rewrite -[S `\` B]setCK; apply: open_closedC; rewrite openE=> x hx.
case: (pselect (B x))=> hBx.
  have hAx : A x := norm_retraction_subset hR hBx.
  have hN : nbhs (x : XT) A by rewrite openE in hA; exact: hA.
  apply: filterS hN=> y hAy [hSy hBy]; apply: hBy.
  have hh := submanifold_closure_retraction hR hAy; exact: hh (hSB y hSy).
have hSx : ~ S x by move=> hSx; exact: hx (conj hSx hBx).
have hN : nbhs (x : XT) (~` S).
  have hO : @open XT (~` S) by exact: closed_openC.
  by rewrite openE in hO; exact: hO.
by apply: filterS hN=> y hy [hSy _].
Qed.
End IndecomposableSubmanifoldClosure.
