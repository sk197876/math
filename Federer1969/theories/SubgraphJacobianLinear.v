(** Federer (1969), 4.5.9, proof of (1), p. 486: the linear part of the
    computation [J_n g(x)]^2 = 1 + sum_i [D_i f(x)]^2.  For linear maps
    G : R^n -> R^(n+1) and L : R^n -> R with p o G = 1 and
    Y_(n+1) o G = L (the differential of g = (1, f) at a point where f is
    differentiable), [J_n G]^2 = 1 + sum_i L(e_i)^2.  The proof uses an
    orthonormal basis with orthogonal images (1.7.3), the product formula
    for J_n (3.2.3, p. 244, by 1.7.5) and 1.7.9 for the sum of squares. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom InnerProductUP InnerNorm
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  CoordinateProjection OrthonormalFamilies OrthogonalImageBasis
  EuclideanLinearJacobian EuclideanOrthonormalJacobian HomInner
  HomInnerCoordinates ScalarInnerProduct EuclideanBlockLinear
  NormalTopSlab SubgraphGraphMap.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SubgraphJacobianLinear.
Variable R : realType.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation p := (@normal_top_projection R n).
Local Notation Y := (@normal_top_height R n).
Local Notation BZ := (@euclidean_inner_product R n).
Local Notation BX := (@euclidean_inner_product R (n + 1)).
Local Notation c := (@coordinate_basis R n).

(** Source for [subgraph_height_inner_split]: y . z = p(y) . p(z) +
    y_(n+1) z_(n+1) for y, z in R^(n+1), the orthogonal block
    decomposition R^(n+1) = R^n x R (2.6.5, p. 120; 1.7.1); used in
    Federer 4.5.9, proof of (1), p. 486.  Supporting lemma. *)
Lemma subgraph_height_inner_split (y z : X) :
  BX y z = BZ (p y) (p z) + Y y * Y z.
Proof.
rewrite -[y]subgraph_join_split -[z]subgraph_join_split.
rewrite euclidean_block_join_inner !subgraph_join_projection.
rewrite !subgraph_join_height /= !ffunE; congr (_ + _).
by rewrite /euclidean_inner_product big_ord1 !ffunE.
Qed.

(** Source for [subgraph_orthogonal_square_product]: if a_i a_j = 0 for
    i != j, then prod_i (1 + a_i^2) = 1 + sum_i a_i^2; the last step of
    the computation of [J_n g(x)]^2 in Federer 4.5.9, proof of (1),
    p. 486.  Supporting lemma (supplied proof detail). *)
Lemma subgraph_orthogonal_square_product (a : 'I_n -> R) :
  (forall i j, i != j -> a i * a j = 0) ->
  \prod_i (1 + a i ^+ 2) = 1 + \sum_i a i ^+ 2.
Proof.
move=> hA; have [[k hk]|hNone] := pselect (exists k, a k != 0).
  have hZero j : j != k -> a j = 0.
    move=> hjk; have := hA j k hjk.
    by move/eqP; rewrite mulf_eq0 (negPf hk) orbF => /eqP.
  rewrite (bigD1 k) // [in RHS](bigD1 k) //=.
  rewrite [X in _ * X]big1; last first.
    by move=> j hj; rewrite hZero // expr0n addr0.
  rewrite [X in _ + (_ + X)]big1 ?mulr1 ?addr0 //.
  by move=> j hj; rewrite hZero // expr0n.
have hZero j : a j = 0.
  by apply: contrapT => /eqP hj; apply: hNone; exists j.
by rewrite !big1 ?addr0 // => j _; rewrite hZero // expr0n ?addr0.
Qed.

(** Source for [subgraph_coordinate_orthonormal]: the standard basis
    e_1, ..., e_n of R^n is orthonormal (1.7.1, p. 28), as used in
    Federer 4.5.9, proof of (1), p. 486.  Supporting lemma. *)
Lemma subgraph_coordinate_orthonormal : orthonormal_family BZ c.
Proof.
by move=> i j; rewrite euclidean_inner_basis /coordinate_basis ffunE eq_sym.
Qed.

(** Source for [subgraph_linear_jacobian_sqr]: "[J_n g(x)]^2 = 1 +
    sum_(i=1)^n [D_i f(x)]^2", Federer 4.5.9, proof of (1), p. 486, for
    the differential G = Dg(x) with p o G = 1 and Y_(n+1) o G = L =
    Df(x).  Federer's proof expands <e_1 ^ ... ^ e_n, wedge_n G>; here
    J_n G is computed in an orthonormal basis with orthogonal images
    (1.7.3, p. 30; 3.2.3, p. 244) and 1.7.9, p. 35 identifies the sum of
    squares.  Supporting lemma (linear case). *)
Lemma subgraph_linear_jacobian_sqr (G : Hom Z X) (L : Hom Z R^o) :
  (forall v, p (G v) = v) -> (forall v, Y (G v) = L v) ->
  euclidean_linear_jacobian n G ^+ 2 = 1 + \sum_i (L (c i) : R) ^+ 2.
Proof.
move=> hp hY.
have hG u w : BX (G u) (G w) = BZ u w + L u * L w.
  by rewrite subgraph_height_inner_split !hp !hY.
have [e [he [ho hImg]]] := @orthonormal_orthogonal_image_basis R Z X BZ BX
  (@euclidean_inner_productP R n) (@euclidean_inner_productP R (n + 1))
  (hom_as_linear G) n c (@coordinate_basisP R n).
have hImg' i j : i != j -> BX (G (e i)) (G (e j)) = 0 by exact: hImg.
rewrite (euclidean_jacobian_orthogonal_frame_images ho hImg').
rewrite -prodrXl.
under eq_bigr => i _ do rewrite inner_norm_sqr hG ho eqxx -expr2.
rewrite subgraph_orthogonal_square_product; last first.
  by move=> i j hij; have := hImg' i j hij; rewrite hG ho (negPf hij) add0r.
congr (_ + _).
have hS := @hom_inner_orthonormal_sum R Z R^o BZ (fun x y : R => x * y)
  (@euclidean_inner_productP R n) (@scalar_inner_productP R) n c
  (@coordinate_basisP R n).
rewrite (eq_bigr (fun i => L (e i) * L (e i))); last first.
  by move=> i _; rewrite expr2.
rewrite -(hS n e he ho L L) (hS n c (@coordinate_basisP R n)
  subgraph_coordinate_orthonormal L L).
by apply: eq_bigr => i _; rewrite expr2.
Qed.

End SubgraphJacobianLinear.
