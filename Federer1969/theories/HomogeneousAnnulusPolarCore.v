(** Federer (1969), 5.2.8(1), (3), (5), p. 544, through the polar
    formula of 3.2.13, p. 250. For a positively homogeneous scalar
    kernel and a set of radii, the integral of the kernel cut off to
    the corresponding radial set is the sphere integral times the radial
    integral of r^(m+lambda-1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormMetric EuclideanLebesgueDimensions
  LebesgueScalarMeasure HausdorffMeasure PolarUnitSphereFormula PolarUnitSphereIntegral
  RealPower RealPowerSuccessor RealPowerNaturalHausdorff
  MeasureUP MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension PartialDensityProduct SummableRealFunctionUP SummableRealArithmetic
  TotalScalarCutoff ExtendedRealOrderTopology EssentialHomogeneityUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AnnulusPolarCore.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) (m-1)).
Local Notation hH := (@hausdorff_measure_is_measure R (inner_metric_space ip) (m-1)).
Local Notation S := ([set x : X | N x = 1]).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation hL := (lebesgue_scalar_is_measure R).
Variable f : X -> R^o.

(** Source for [homogeneous_radial_polar_integral]: Federer 5.2.8,
    p. 544, the polar computation of 3.2.13 behind the identities
    int_{B(0,rho)-B(0,eps)} |w|^delta ||K(w)|| dL^m w
      = kappa int_eps^rho r^(m+lambda+delta-1) dr
    and int_{B(0,rho)-B(0,eps)} K dL^m = int_eps^rho r^(-1) 0 dr.
    The set A of the cut-off consists of the points whose norm lies in
    the set P of radii. On the sphere of radius r the cut kernel is
    r^lambda times the kernel on the unit sphere or zero, according as
    r lies in P or not. *)
Theorem homogeneous_radial_polar_integral (A : set X) (P : set R) (J : R -> R)
    degree kappa c :
  (0 < m)%N ->
  kernel_positively_homogeneous degree f ->
  is_measure_subset_integral H S (real_total_integrand f) kappa%:E ->
  (forall x, A x <-> P (N x)) ->
  is_measure_integrable mu (real_total_integrand (fun x => if pselect (A x) then f x else 0)) ->
  (forall r, 0 < r -> J r = if pselect (P r) then real_power r (m%:R+degree-1) else 0) ->
  (forall r, r <= 0 -> J r = 0) ->
  is_measure_integral L (real_total_integrand J) c%:E ->
  is_measure_integral mu (real_total_integrand (fun x => if pselect (A x) then f x else 0))
    (kappa*c)%:E.
Proof.
move=> hDim hHom hKappa hAP hInt hJpos hJneg hJ.
pose g := fun x => if pselect (A x) then f x else 0.
have [a [ha hPolar]] := @polar_unit_sphere_integral_formula R m g hDim hInt.
have hCut := measure_integral_graph_equivalent
  (fun x y => total_scalar_cutoff_integrand_graph S f x y) hKappa.
have hNormScale r u : 0 < r -> S u -> N (r *: u) = r.
  move=> hr hu; change (N u = 1) in hu.
  by rewrite (real_seminorm_scale hN.1) (gtr0_norm hr) hu mulr1.
have hSlice r : 0 < r -> partial_function_graph
    (weighted_unit_sphere_integral (real_total_integrand g)) r (kappa * J r)%:E.
  move=> hr.
  pose cr := if pselect (P r) then real_power r degree else 0.
  have hInner : partial_function_graph (unit_sphere_dilation_integral (real_total_integrand g))
      r (cr * kappa)%:E.
    apply/unit_sphere_dilation_integral_graph.
    have hScaled := @real_total_integral_scale R X H hH _ _ cr hCut.
    apply: (measure_integral_graph_equivalent _ hScaled)=> u y.
    rewrite real_total_integrand_graph partial_function_zero_extension_graph.
    change (((cr * total_scalar_cutoff S f u)%:E = y) <->
      (S u /\ partial_function_graph (real_total_integrand g) (r *: u) y) \/ (~ S u /\ y = 0%E)).
    rewrite real_total_integrand_graph.
    case: (pselect (S u))=> hu.
    - have hg : g (r *: u) = cr * f u.
        have hu0 : u != 0.
          apply/eqP=> hu0; move: hu; rewrite /= hu0 (real_seminorm_zero hN.1)=> h01.
          by move: (@ltr01 R); rewrite h01 ltxx.
        rewrite /g /cr; case: (pselect (A (r *: u)))=> hA; case: (pselect (P r))=> hP.
        + by rewrite (hHom u r hu0 hr).
        + by exfalso; apply: hP; rewrite -(hNormScale r u hr hu); exact: (hAP _).1 hA.
        + by exfalso; apply: hA; apply/(hAP _).2; rewrite (hNormScale r u hr hu).
        + by rewrite mul0r.
      rewrite total_scalar_cutoff_on // hg; split.
      + by move=> hy; left.
      + by move=> [[_ hy]|[hn _]].
    - rewrite total_scalar_cutoff_off // mulr0; split.
      + by move=> hy; right; split.
      + by move=> [[hn _]|[_ hy]].
  apply/partial_density_product_graph.
  exists (cr * kappa)%:E, (r^+(m-1))%:E; split; first exact hInner.
  split; first reflexivity.
  rewrite -EFinM (hJpos r hr) /cr.
  case: (pselect (P r))=> hP; last by rewrite !mul0r mulr0.
  have hDim1 : (1 <= m)%N := hDim.
  have hCast : ((m-1)%N)%:R = (m%:R-1 : R) by rewrite natrB.
  have hPowers : real_power r degree * r^+(m-1) = real_power r (m%:R+degree-1).
    rewrite -(@real_power_natural_exponent R r (m-1)%N (ltW hr))
      -real_power_add_exponents_positive // hCast.
    congr (real_power _ _); ring.
  by rewrite -hPowers /=; congr (_%:E); ring.
have hScaledJ := @real_total_integral_scale R R L hL _ _ kappa hJ.
have hRadial : is_measure_subset_integral L [set r : R | 0 < r]
    (weighted_unit_sphere_integral (real_total_integrand g)) (kappa * c)%:E.
  apply: (measure_integral_graph_equivalent _ hScaledJ)=> r y.
  rewrite real_total_integrand_graph partial_function_zero_extension_graph.
  case: (ltP 0 r)=> hr.
  - have hW := hSlice r hr; split.
    + by move=> <-; left.
    + move=> [[_ hy]|[hn _]]; last by [].
      exact: (partial_function_single_valued hW hy).
  - rewrite (hJneg r hr) mulr0; split.
    + move=> <-; right; split; last by [].
      by move=> /= h; move: hr; rewrite leNgt h.
    + by move=> [[h _]|[_ ->]]; first by move: hr; rewrite leNgt h.
rewrite (measure_integral_unique hRadial hPolar).
exact ha.
Qed.
End AnnulusPolarCore.
