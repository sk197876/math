(** Federer (1969), 4.2.9, p. 407, with 4.1.32, pp. 392-393: affine
    planes for the affine deformation chains from sigma_i o tau_a to
    sigma_(i+1) o tau_a.  The plane hypothesis of 4.1.32 asks, for an
    m-simplex E, for an affine plane of dimension m + 1 containing the
    segments from f(x) to g(x), x in E.  In 4.2.9 these segments lie in
    the convex hull of m + 2 points (4.2.6, p. 404), and such a hull
    lies in an affine plane of dimension at most m + 1 (4.1.32,
    p. 392).  Here this plane is enlarged to one of dimension exactly
    m + 1 <= n by an extended basis of R^n (1.6.3, p. 25).  Also: the
    convex hull of a vertex family with one point added, and the
    translate of a convex hull. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import ModuleQuotient SubspaceCarrier LinearBasis
  FiniteCoordinates FiniteSpans FiniteSpanSpace FiniteIndependence
  FiniteDimension FiniteBasisComparison FiniteBasisExtension
  GrassmannSubspaces GrassmannAbbreviations EuclideanInnerProduct
  AffineSubspaceSpace InnerConvex ConvexHull CurrentSimplexFrame
  PolyhedralCurrentGenerators SimplexHullAffinePlane
  SimplexAffinePlaneUnivalence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DeformationPlane.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation hull A := (@convex_hull R X A).

(** Source for [deformation_grassmann_extend]: supporting lemma for
    Federer 4.2.9, p. 407 (the planes of 4.1.32, pp. 392-393): a
    d-dimensional linear subspace of R^n lies in an e-dimensional one
    whenever d <= e <= n, by extending a basis of it to a basis of R^n
    (1.6.3, p. 25). *)
Lemma deformation_grassmann_extend d e (W0 : G X d) :
  (d <= e)%N -> (e <= n)%N ->
  exists Z : G X e, forall x, grassmann_val W0 x -> grassmann_val Z x.
Proof.
move=> hde hen.
have [bb hbb] := grassmann_proof W0.
pose ee (i : 'I_d) : X := subspace_val (bb i).
have hee : finite_independent ee.
  exact: (@finite_independent_map R (Finite.clone 'I_d _)
    (subspace_space (grassmann_val W0)) X
    (subspace_inclusion (grassmann_val W0)) bb
    (@subspace_val_injective R X (grassmann_val W0))
    (finite_basis_independent hbb)).
have [N [hdN [f [hfB hfe]]]] := @finite_basis_extension R X d ee hee n
  (@coordinate_basis R n) (@coordinate_basisP R n).
have hN : N = n := finite_basis_size hfB (@coordinate_basisP R n).
have heN : (e <= N)%N by rewrite hN.
pose gg (j : 'I_e) : X := f (widen_ord heN j).
have hgg : finite_independent gg.
  exact: (@finite_independent_widen _ _ _ _ heN _
    (finite_basis_independent hfB)).
pose S := finite_span_subspace gg.
exists (@GrassmannSubspace R X e S
  (ex_intro _ (finite_span_basis gg) (finite_span_basisP hgg))).
move=> x hx /=.
have hAll : forall y : subspace_space (grassmann_val W0),
    S (subspace_val y).
  apply: (basis_induction hbb)=> [|y z hy hz|c y hy|i].
  - rewrite linear0; exact: subspace_zero.
  - rewrite linearD; exact: subspace_add hy hz.
  - rewrite linearZ; exact: subspace_scale hy.
  - have -> : subspace_val (bb i) = gg (widen_ord hde i).
      rewrite /gg -/(ee i) -hfe; congr f; exact: val_inj.
    exact: finite_span_generator.
by have := hAll (subspace_lift hx); rewrite subspace_liftE.
Qed.

(** Source for [deformation_hull_plane]: supporting lemma for Federer
    4.2.9, p. 407: the convex hull of m + 2 points of R^n lies in an
    affine plane of dimension exactly m + 1 when m + 1 <= n, as required
    by the plane hypothesis of 4.1.32, pp. 392-393 (the hull lies in a
    plane of dimension at most m + 1, 4.1.32, p. 392, which is then
    enlarged). *)
Lemma deformation_hull_plane m (w : 'I_m.+2 -> X) : (m.+1 <= n)%N ->
  exists (b : X) (Z : G X m.+1),
    @polyhedral_simplex_vertex_hull R n m.+1 w `<=` affine_coset b Z.
Proof.
move=> hmn.
have [d [A [hd [[b [W0 ->]] hA]]]] :=
  @simplex_hull_affine_plane_exists R n m.+1 w.
have [Z hZ] := deformation_grassmann_extend W0 hd hmn.
by exists b, Z=> x /hA hx; exact: hZ.
Qed.

(** Source for [deformation_family_extend]: the vertex family
    (w_0, ..., w_m, e) obtained by adding one point; supporting
    definition for Federer 4.2.9, p. 407 (the convex hull of
    {xi(c)} u sigma_i(E), 4.2.6, p. 404). *)
Definition deformation_family_extend m (w : 'I_m.+1 -> X) (e : X) :
    'I_m.+2 -> X :=
  fun j => if unlift ord_max j is Some k then w k else e.

(** Source for [deformation_family_extend_lift]: the first m + 1 points
    of the extended family are the given ones; supporting lemma for
    Federer 4.2.9, p. 407. *)
Lemma deformation_family_extend_lift m (w : 'I_m.+1 -> X) e k :
  deformation_family_extend w e (lift ord_max k) = w k.
Proof. by rewrite /deformation_family_extend liftK. Qed.

(** Source for [deformation_family_extend_max]: the last point of the
    extended family is the added one; supporting lemma for Federer
    4.2.9, p. 407. *)
Lemma deformation_family_extend_max m (w : 'I_m.+1 -> X) e :
  deformation_family_extend w e ord_max = e.
Proof. by rewrite /deformation_family_extend unlift_none. Qed.

(** Source for [deformation_hull_extend]: the convex hull of a family
    lies in the convex hull of the extended family; supporting lemma
    for Federer 4.2.9, p. 407 (4.2.6, p. 404). *)
Lemma deformation_hull_extend m (w : 'I_m.+1 -> X) e :
  hull [set x | exists i, w i = x] `<=`
    hull [set x | exists j, deformation_family_extend w e j = x].
Proof.
apply: convex_hull_least; last exact: convex_hull_convex.
move=> x [i <-]; apply: convex_hull_includes.
by exists (lift ord_max i); rewrite deformation_family_extend_lift.
Qed.

(** Source for [deformation_hull_extend_point]: the added point lies in
    the convex hull of the extended family; supporting lemma for Federer
    4.2.9, p. 407 (the point xi(c) of 4.2.6, p. 404). *)
Lemma deformation_hull_extend_point m (w : 'I_m.+1 -> X) e :
  hull [set x | exists j, deformation_family_extend w e j = x] e.
Proof.
apply: convex_hull_includes.
by exists ord_max; rewrite deformation_family_extend_max.
Qed.

(** Source for [deformation_hull_translate]: tau_a maps the convex hull
    of w_0, ..., w_m into the convex hull of w_0 + a, ..., w_m + a;
    supporting lemma for Federer 4.2.9, p. 407 (simplexes E and their
    translates tau_a(E)). *)
Lemma deformation_hull_translate m (w : 'I_m.+1 -> X) (a x : X) :
  hull [set y | exists i, w i = y] x ->
  hull [set y | exists i, w i + a = y] (x + a).
Proof.
pose H := hull [set y | exists i, w i + a = y].
have hsub : hull [set y | exists i, w i = y] `<=` [set y | H (y + a)].
  apply: convex_hull_least.
    by move=> y [i <-]; apply: convex_hull_includes; exists i.
  move=> y y' hy hy' t ht0 ht1.
  have e : (1 - t) *: y + t *: y' + a = (1 - t) *: (y + a) + t *: (y' + a).
    by rewrite !scalerDr addrACA -scalerDl subrK scale1r.
  have hc := @convex_hull_convex R X [set y | exists i, w i + a = y]
    (y + a) (y' + a) hy hy' t ht0 ht1.
  by rewrite /= e.
exact: hsub.
Qed.
End DeformationPlane.
