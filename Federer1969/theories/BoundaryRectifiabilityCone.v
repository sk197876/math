(** Federer (1969), 4.2.15, p. 412: the cone over a cycle.  For a
    compactly supported current T of positive degree with
    boundary T = 0, the point cone delta_a join T of 4.1.11, p. 365,
    satisfies boundary (delta_a join T) = T, and its mass is at most
    r M(T) when spt T is contained in B(a,r).  This is the
    application of 4.1.10 and 4.1.11 on p. 412 ("In both cases
    4.1.10, 11 imply ..."), with the factor 1/(m+1) of 4.1.11
    dropped. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading ExteriorPowers
  ExteriorHomogeneousProducts CurrentCoefficientNorms CurrentDomain
  CurrentSpaces CurrentBoundary CurrentIntegrationCriterion CurrentMassSealed
  CurrentCompactSmoothValue CurrentDirac CurrentDiracSmooth
  CurrentCompactElementaryPushforwards CurrentJoinSealed
  CurrentJoinBoundaryDegree CurrentJoinBoundaryFirstZero CurrentJoinConeMass
  CurrentJoinFiniteLinearity
  CurrentDegreeTransportIdentity CurrentOrientationSealed
  CurrentOrientationAlmost CurrentExteriorProductMass
  CurrentExteriorOperatorMassBound CurrentAffineConstantWeightBound
  NormalisedCurrentSealed DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP PartialFunctionUP PartialFunctionBasic
  PartialExtendedOrderLoci SummableRealFunctionUP MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasureIntegralUP MeasureIntegralBounds
  MeasureIntegralComparison CurrentMassBasic MeasureNonnegativeLowerIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PointConeCycle.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation XT := (current_domain R n Full).
Local Notation C k := (@current_space R h2 n Full hFull k).
Local Notation Compact k T := (@compact (real_norm_metric_space hNX)
  (@current_support R h2 n Full hFull k T)).
Variable b : X.
Local Notation D := (@dirac_current R h2 n Full hFull b).
Local Notation hD := (@current_compact_dirac_support R h2 n Full hFull b
  Logic.I).
Variable j : nat.
Variable T : C j.+1.
Hypothesis hCompact : Compact j.+1 T.

(** Source for [point_cone]: the cone delta_b join T of Federer
    4.1.11, p. 365, over the compactly supported current T. *)
Definition point_cone : C j.+2 :=
  @CurrentJoin.value R h2 n 0%N j.+1 D T hD hCompact.

(** Source for [join_point_zero_current]: the cone over the zero
    current vanishes, Federer 4.1.11, p. 365 (linearity of the
    join). *)
Lemma join_point_zero_current (Y : C j) (hY : Compact j Y) :
  Y = 0 -> @CurrentJoin.value R h2 n 0%N j D Y hD hY = 0.
Proof. by move=> hY0; subst Y; exact: current_join_second_zero. Qed.

(** Source for [point_cone_boundary_cycle]: if boundary T = 0,
    then boundary (delta_b join T) = T, Federer 4.1.10, p. 364,
    and 4.1.11, p. 365, third display, as used in 4.2.15, p. 412. *)
Theorem point_cone_boundary_cycle :
  @current_boundary R h2 n j Full hFull T = 0 ->
  @current_boundary R h2 n j.+1 Full hFull point_cone = T.
Proof.
move=> hCycle.
have hBoundary := @current_join_boundary_first_zero R h2 n j D T hD hCompact.
rewrite /current_join_boundary /current_join_successor
  current_degree_transport_identity in hBoundary.
rewrite /point_cone hBoundary.
rewrite (@dirac_current_total R h2 n Full hFull b Logic.I hD) scale1r.
by rewrite join_point_zero_current // subr0.
Qed.

(** Source for [point_cone_mass_bound]: M(delta_b join T) <= d M(T)
    when |x - b| <= d on spt T, Federer 4.1.11, p. 365, with the
    factor 1/(m+1) bounded by 1, as used in 4.2.15, p. 412. *)
Theorem point_cone_mass_bound
    (hT : @is_integration_representable_current R h2 n j.+1 Full hFull T)
    (mass d : R) :
  @CurrentMass.value R h2 n j.+1 Full hFull T = mass%:E ->
  0 <= d ->
  (forall x, @current_support R h2 n Full hFull j.+1 T x -> NX (x - b) <= d) ->
  (@CurrentMass.value R h2 n j.+2 Full hFull point_cone <= (d * mass)%:E)%E.
Proof.
move=> hMass hd hDistance.
pose mu := @NormalisedCurrent.measure R h2 n j.+1 Full hFull T hT.
pose hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n j.+1 Full hFull T hT)).
pose w := fun x : XT => NX (set_val x - b).
pose weight := @current_join_cone_weight R h2 n j.+1 b T hT.
have hAlmost : measure_almost_everywhere mu
    (partial_extended_le_locus weight (real_total_integrand w)).
  apply: (@measure_almost_everywhere_mono R XT mu hm _ _ _
    (@current_orientation_unit_mass R h2 n j.+1 Full hFull T hT)).
  move=> x [eta [hEta hUnit]].
  pose a := @current_vector_mass R h2 n (1 + j.+1)%N
    (exterior_product (exterior_first_inclusion X (set_val x - b)) eta).
  have hGraph : partial_function_graph weight x a%:E.
    apply/(@current_join_cone_weight_graph R h2 n j.+1 b T hT x a%:E).
    by exists eta; split.
  have hCap : a <= w x.
    have hWedge := @current_exterior_product_mass_bound R h2 n 1%N j.+1
      (exterior_first_inclusion X (set_val x - b)) eta.
    by rewrite hUnit mulr1 current_first_vector_mass in hWedge.
  exists a%:E, (w x)%:E; split; first exact: hGraph.
  split; first by apply/real_total_integrand_graph.
  by rewrite lee_fin.
have hIntegral := @measure_lower_integral_monotone R XT mu hm
  weight (real_total_integrand w) hAlmost.
have hBound := @current_original_variation_bounded_integral R h2 n j.+1
  Full hFull T hT mass d w hMass
  (fun x hx => @hDistance (set_val x) hx).
have hCone := @current_join_point_cone_mass_bound R h2 n j.+1 b T hT hCompact.
have hProduct : (0 <= d * mass)%R.
  apply: mulr_ge0; first exact: hd.
  rewrite -lee_fin -hMass.
  exact: current_mass_nonnegative.
apply: (le_trans hCone); apply: (le_trans _ (le_trans hIntegral hBound)).
have hFactor : ((j.+2%:R : R)^-1 <= 1)%R.
  by rewrite invf_le1 ?ler1n ?ltr0n.
have hLower : (0 <= measure_lower_integral mu weight)%E.
  apply: (@measure_lower_integral_nonnegative R XT mu hm weight).
  apply: (@measure_almost_everywhere_mono R XT mu hm _ _ _
    (@current_orientation_unit_mass R h2 n j.+1 Full hFull T hT)).
  move=> x [eta [hEta _]].
  exists (@current_vector_mass R h2 n (1 + j.+1)%N
    (exterior_product (exterior_first_inclusion X (set_val x - b)) eta))%:E.
  split.
    apply/(@current_join_cone_weight_graph R h2 n j.+1 b T hT x).
    by exists eta; split.
  rewrite lee_fin.
  exact: real_seminorm_nonnegative
    (@current_vector_mass_real_norm R h2 n (1 + j.+1)%N).1 _.
case: (measure_lower_integral mu weight) hLower => [v||] //= hv.
- rewrite -EFinM lee_fin; rewrite lee_fin in hv.
  by rewrite -[X in (_ <= X)%R]mul1r; apply: ler_wpM2r.
- exact: leey.
Qed.
End PointConeCycle.
