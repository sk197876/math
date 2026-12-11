(** Federer (1969), 4.2.11, printed pp. 408–409: "If E is a subset of R^n,
    I^m_1(E) = 0 and 0 < m < n, then for almost all (in the sense of
    2.7.16(7)) (n-m-1) dimensional affine subspaces V of R^n,
    H^m[f(E cap dmn f)] = 0 whenever f is a projection with centre V."
    This file states the lemma for the invariant measure gamma of
    2.7.16(7), p. 141, on the (n-m-1) dimensional affine subspaces, as
    constructed in AffineSubspaceInvariantMeasure.v from a normalised Haar
    measure theta on O(n) and a member p of O*(n,m+1); gamma is the image
    of theta x L^(m+1) under (s,y) |-> s(p^{-1}{y}). The projections are
    given by the formula of 4.2.4: c in V, and linear maps alpha, beta
    vanishing on V - c. The literal relation of 4.2.4 is treated in
    ProjectionNullImageCentral.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric
  FiniteCoordinates EuclideanProjectionSpace EuclideanProjectionMetric
  EuclideanOrthogonalInvariantMeasures OrthogonalInjectionSpaces
  IsotropyGroupTopology LinearGroupTopology LinearGroupSealed HomogeneousSpaceUP
  CompactGroupHaarNormalisation AffineSubspaceSpace OrthogonalProjectionFibres
  AffineSubspaceParametrisation AffineSubspaceInvariantMeasure
  IntegralGeometricMeasure HausdorffMeasure MeasureUP MeasureAlmostUP
  EuclideanLebesgueDimensions
  MeasureAlmostBasic MeasurePushforward ProductMeasure
  ProjectionNullImageParameter ProjectionNullImageCore.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [federer_4_2_11_central_image]: Federer 4.2.11,
    pp. 408–409, with the projections f with centre V written by the
    formula f(x) = c + beta(x-c)/alpha(x-c) of 4.2.4, p. 401. *)
Theorem federer_4_2_11_central_image (R : realType) (n m : nat)
    (hmn : (m < n)%N)
    (mulO : euclidean_orthogonal_group R n -> euclidean_orthogonal_group R n ->
      euclidean_orthogonal_group R n)
    (invO : euclidean_orthogonal_group R n -> euclidean_orthogonal_group R n)
    (eO : euclidean_orthogonal_group R n)
    (hO : is_subgroup_restriction
      (linear_group_mul (@euclidean_inner_productP R n) (@coordinate_basisP R
        n))
      (linear_group_inv (@euclidean_inner_productP R n) (@coordinate_basisP R
        n))
      (linear_group_unit (@euclidean_inner_productP R n) (@coordinate_basisP R
        n))
      (euclidean_orthogonal_group R n) mulO invO eO)
    (theta : set (euclidean_orthogonal_group R n) -> \bar R)
    (htheta : is_normalised_haar_measure mulO theta)
    (p : orthogonal_projection_metric_space R n (n - (n - m.+1)))
    (E : set (inner_metric_space (@euclidean_inner_productP R n))) :
  (0 < m)%N -> @integral_geometric_measure R n m (ltnW hmn) 1 E = 0%E ->
  measure_almost_everywhere
    (@affine_invariant_measure R n (n - m.+1) (leq_subr _ _) mulO p theta
      htheta)
    [set V | forall c (alpha : {linear R_n R n -> R^o})
        (beta : {linear R_n R n -> R_n R n}),
      affine_points V c ->
      (forall x, affine_points V x -> alpha (x - c) = 0 /\ beta (x - c) = 0) ->
      @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R
        n)) m
        (central_image c alpha beta E) = 0%E].
Proof.
move=> hm0 hE.
have hth : is_measure theta by have [[Th [_ hm _ _]] _] := htheta.
have hk : (n - (n - m.+1))%N = m.+1 by rewrite subKn.
have hc := @projection_null_image_parameters R n mulO invO eO hO theta htheta
  hth
  m _ hk (ltnW hmn) p E hm0 hE.
rewrite /measure_almost_everywhere /affine_invariant_measure
  /measure_pushforward.
have -> : @affine_product_measure R n (n - m.+1) mulO theta htheta =
    product_measure hth (@euclidean_lebesgue_is_measure R (n - (n - m.+1))).
  exact: projection_parameter_product_irrelevance.
apply: (measure_null_subset (product_measure_is_measure hth
  (@euclidean_lebesgue_is_measure R (n - (n - m.+1)))) _ hc).
move=> [s y] hnot hz; apply: hnot=> c alpha beta hcV hvan.
have hpts x : affine_points (affine_parametrisation (leq_subr _ _) p (s, y)) x
  <->
    euclidean_projection_linear (orbit_map (orthogonal_projection_action
      (@euclidean_inner_productP R (n - (n - m.+1)))
        (@euclidean_inner_productP R n)
      (@coordinate_basisP R n) hO) p s) x = y.
  by rewrite (affine_parametrisation_fibre (leq_subr _ _) hO p s y)
    projection_fibreE.
apply: hz; first exact/hpts.
move=> w hw.
have hcw : affine_points (affine_parametrisation (leq_subr _ _) p (s, y)) (c +
  w).
  by apply/hpts; rewrite linearD hw addr0; exact/hpts.
by have := hvan _ hcw; rewrite addrC addKr.
Qed.
