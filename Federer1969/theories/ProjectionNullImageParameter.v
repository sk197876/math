(** Federer (1969), 4.2.11, printed pp. 408–409: the use of 2.10.16 in the
    proof. If A is a Borel subset of R^n with I^k_1(A) = 0 and 0 < k <= n,
    then for every p in O*(n,k) the set of (s,y) in O(n) x R^k for which
    the plane s(p^{-1}{y}) meets A is (theta_n x L^k)-null. The degree k is
    a free variable, so that consumers may apply the lemma to compositions
    q o p in O*(n,m) without casting n - (n - m) to m. The proof
    substitutes k = n - d and uses the integral formula
    affine_parameter_count_integral of 2.10.16, p. 178. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric
  FiniteCoordinates EuclideanProjectionSpace EuclideanProjectionMetric
  EuclideanOrthogonalInvariantMeasures OrthogonalInjectionSpaces
  OrthogonalGroupTopology IsotropyGroupTopology LinearGroupTopology
  LinearGroupSealed HomogeneousSpaceUP CompactGroupHaarNormalisation
  OrthogonalProjectionProbability AffineSubspaceSpace
    AffineSubspaceInvariantMeasure
  ProjectionJointMultiplicity IntegralGeometricMeasure ProjectionBeta
  EuclideanLebesgueDimensions PartialFunctionBasic PartialFunctionUP
  PartialExtendedOrderLoci MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasurableFunctionUP MeasureIntegralUP
  MeasureNonnegativeZero ProductMeasure CountingMeasure CountingInjectionBound
  MappingMultiplicity AffineParameterMultiplicity TopologicalBorel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section ParameterNull.
Variable R : realType.
Variable n : nat.
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation hbn := (@coordinate_basisP R n).
Local Notation O := (euclidean_orthogonal_group R n).
Local Notation En := (inner_metric_space hBn).
Variables (mulO : O -> O -> O) (invO : O -> O) (eO : O).
Hypothesis hO : is_subgroup_restriction (linear_group_mul hBn hbn)
  (linear_group_inv hBn hbn) (linear_group_unit hBn hbn) O mulO invO eO.
Variable theta : set O -> \bar R.
Hypothesis htheta : is_normalised_haar_measure mulO theta.
Hypothesis hth : is_measure theta.

(** Source for [projection_parameter_hit]: the set of (s,y) for which
    s(p^{-1}{y}) meets A, supporting Federer 4.2.11, p. 409. Here
    s(p^{-1}{y}) is the fibre of the orbit point p o s^{-1} over y. *)
Definition projection_parameter_hit (k : nat)
    (p : orthogonal_projection_metric_space R n k) (A : set En) :
    set (O * inner_metric_space (@euclidean_inner_productP R k)) :=
  [set z | exists x, A x /\ euclidean_projection_linear
    (orbit_map (orthogonal_projection_action (@euclidean_inner_productP R k)
      hBn hbn hO) p z.1) x = z.2].

Lemma projection_parameter_product_irrelevance (X Y : choiceType)
    (alpha : set X -> \bar R) (beta : set Y -> \bar R)
    (ha ha' : is_measure alpha) (hb hb' : is_measure beta) :
  product_measure ha hb = product_measure ha' hb'.
Proof. by rewrite (Prop_irrelevance ha ha') (Prop_irrelevance hb hb'). Qed.

(** Source for [projection_parameter_null]: "since I^m_1(E) = 0 it
    follows from 2.10.16 that ... for (theta_n x L^k) almost all (s,y)
    the plane s(p^{-1}{y}) does not meet E", Federer 4.2.11, p. 409,
    for a Borel set A. *)
Theorem projection_parameter_null (k : nat) (hkn : (k <= n)%N)
    (p : orthogonal_projection_metric_space R n k) (A : set En) :
  (0 < k)%N -> borel_set A ->
  @integral_geometric_measure R n k hkn 1 A = 0 ->
  product_measure hth (@euclidean_lebesgue_is_measure R k)
    (projection_parameter_hit p A) = 0.
Proof.
move=> hk hA hI.
have [d [hdn e]] : exists d, (d <= n)%N /\ (n - d)%N = k.
  by exists (n - k)%N; rewrite leq_subr subKn.
subst k.
have hi := @affine_parameter_count_integral R n d mulO invO eO hO theta
  htheta p A hk hA.
rewrite (bool_irrelevance hkn (leq_subr d n)) in hI.
rewrite hI mule0 in hi.
have hm := @affine_parameter_measure_is_measure R n d mulO theta htheta.
have hp : measure_almost_everywhere
    (@affine_product_measure R n d mulO theta htheta)
    (partial_extended_nonnegative_locus (partial_function_total
      (fun z => projection_joint_multiplicity A
        (z.2, orbit_map (orthogonal_projection_action
          (@euclidean_inner_productP R (n - d)) hBn hbn hO) p z.1)))).
  apply: (@measure_almost_everywhere_mono R _ _ hm setT _ _
    (measure_almost_everywhere_true hm))=> z _.
  exists (projection_joint_multiplicity A
    (z.2, orbit_map (orthogonal_projection_action
      (@euclidean_inner_productP R (n - d)) hBn hbn hO) p z.1)).
  split=> //; exact: mapping_multiplicity_nonnegative.
have hhalf : (0 < 2^-1 :> R)%R by rewrite invr_gt0 ltr0n.
have hz := nonnegative_integral_zero_superlevel_null hm hi hp hhalf.
have he : product_measure hth (@euclidean_lebesgue_is_measure R (n - d)) =
    @affine_product_measure R n d mulO theta htheta.
  exact: projection_parameter_product_irrelevance.
rewrite he; apply: (measure_null_subset hm _ hz).
move=> z [x [hAx hx]].
exists (projection_joint_multiplicity A
  (z.2, orbit_map (orthogonal_projection_action
    (@euclidean_inner_productP R (n - d)) hBn hbn hO) p z.1)).
split=> //.
have h1 : 1 <= projection_joint_multiplicity A
    (z.2, orbit_map (orthogonal_projection_action
      (@euclidean_inner_productP R (n - d)) hBn hbn hO) p z.1).
  rewrite /projection_joint_multiplicity /mapping_multiplicity /=.
  rewrite -(counting_measure_singleton_value R x).
  apply: (measure_mono (counting_measure_is_measure R _))=> w ->.
  by split.
apply: (lt_le_trans _ h1).
by rewrite lte_fin invf_lt1 ?ltr0n // ltr1n.
Qed.

End ParameterNull.
