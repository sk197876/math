(** Federer (1969), 4.2.11, printed pp. 408–409, literal form: "If E is a
    subset of R^n, I^m_1(E) = 0 and 0 < m < n, then for almost all (in the
    sense of 2.7.16(7)) (n-m-1) dimensional affine subspaces V of R^n,
    H^m[f(E cap dmn f)] = 0 whenever f is a projection with centre V."
    Here f is the projection with centre V onto Y of 4.2.4 (the literal
    relation central_projection), for every affine Y satisfying the
    hypotheses of 4.2.4. The measure is gamma = affine_invariant_measure
    of 2.7.16(7), built from a normalised Haar measure theta on O(n) and p
    in O*(n,m+1). The proof combines federer_4_2_11_central_image with
    the formula of federer_4_2_4. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric
  FiniteCoordinates EuclideanProjectionSpace EuclideanProjectionMetric
  EuclideanOrthogonalInvariantMeasures OrthogonalInjectionSpaces
  IsotropyGroupTopology LinearGroupTopology LinearGroupSealed HomogeneousSpaceUP
  CompactGroupHaarNormalisation AffineMaps AffineSubspaceSpace
  AffineSubspaceInvariantMeasure IntegralGeometricMeasure HausdorffMeasure
  MeasureUP MeasureAlmostUP MeasureAlmostBasic
  ProjectionNullImageCore ProjectionNullImage
  CentralProjectionRelation CentralProjection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [federer_4_2_11]: Federer 4.2.11, pp. 408–409, with the
    projections with centre V of 4.2.4, p. 401. *)
Theorem federer_4_2_11 (R : realType) (n m : nat)
    (hmn : (m < n)%N)
    (mulO : euclidean_orthogonal_group R n -> euclidean_orthogonal_group R n ->
      euclidean_orthogonal_group R n)
    (invO : euclidean_orthogonal_group R n -> euclidean_orthogonal_group R n)
    (eO : euclidean_orthogonal_group R n)
    (hO : is_subgroup_restriction
      (linear_group_mul (@euclidean_inner_productP R n)
        (@coordinate_basisP R n))
      (linear_group_inv (@euclidean_inner_productP R n)
        (@coordinate_basisP R n))
      (linear_group_unit (@euclidean_inner_productP R n)
        (@coordinate_basisP R n))
      (euclidean_orthogonal_group R n) mulO invO eO)
    (theta : set (euclidean_orthogonal_group R n) -> \bar R)
    (htheta : is_normalised_haar_measure mulO theta)
    (p : orthogonal_projection_metric_space R n (n - (n - m.+1)))
    (E : set (inner_metric_space (@euclidean_inner_productP R n))) :
  (0 < m)%N -> @integral_geometric_measure R n m (ltnW hmn) 1 E = 0%E ->
  measure_almost_everywhere
    (@affine_invariant_measure R n (n - m.+1) (leq_subr _ _) mulO p theta
      htheta)
    [set V | forall Y : set (R_n R n),
      @is_affine_subspace_dim R (R_n R n) m Y ->
      affine_points V `&` Y = set0 ->
      (forall S : set (R_n R n), is_affine_subspace S ->
        affine_points V `<=` S -> Y `<=` S -> S = setT) ->
      @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R
        n)) m
        [set y | exists x, E x /\
          central_projection (n - m) (affine_points V) Y x y] = 0%E].
Proof.
move=> hm0 hE.
have hcent := federer_4_2_11_central_image hO htheta p hm0 hE.
move: hcent; apply: measure_almost_everywhere_mono.
  exact: affine_invariant_measure_is_measure.
move=> V hV Y hY hdisj hgen.
have hVd : @is_affine_subspace_dim R (R_n R n) (n - m - 1) (affine_points V).
  by rewrite -subnDA addn1; exact: (proj2_sig V).
have hc0 := hVd; case: hc0=> a [W hW].
have hc : affine_points V a by rewrite hW; exact: affine_coset_base.
have [alpha [beta [hk _ _ _ hrel]]] := federer_4_2_4 hmn hVd hY hdisj hgen hc.
have -> : [set y | exists x, E x /\
    central_projection (n - m) (affine_points V) Y x y] =
    central_image a alpha beta E.
  apply/seteqP; split=> y.
  - by move=> [x [hx /hrel [ha ->]]]; exists x.
  - move=> [x [hx ha] <-]; exists x; split=> //.
    by apply/hrel; split.
exact: hV a alpha beta hc hk.
Qed.
