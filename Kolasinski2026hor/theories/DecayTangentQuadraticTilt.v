(** Kolasiński, Lemma 9.6(3). At a Lebesgue point of the tangent
    map of a finite compact cut, the quadratic tilt divided by the
    mth power of the radius tends to zero. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  FiniteCoordinates HomSpaceTopology EuclideanHomOperator MetricClosedBalls EuclideanClosedBallCompact
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasurePushforward MeasureSubsetIntegral MeasureDensity
  MeasureLebesgueSet MeasureMeanFunction MeasureDerivates CoveringLimitGraphEquivalence MeasureDerivationContext CenteredBallRelations
  CenteredFiniteDerivateRadiusLimits FiniteEuclideanDerivationContext PositiveRadiusLimits PositiveRadiusLimitBounds
  MetricDensities MetricDensityNumericalBounds ExtendedRealBounds EuclideanBallVolume TopologicalBorel RadonMeasureUP
  RadonBorelRegularity BorelRegularMeasureUP ContinuousRadonDensity MeasurableDistanceTo BorelFunctionUP SobolevTaylorMeasurability
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition PartialZeroExtension PartialExtendedOrderLoci
  MeasureUpperIntegralMonotone MeasureBoundGraphEquivalence SummableRealFunctionUP NuDeformationWeightTransport PushforwardMeasurabilityTransfer MeasureDensityNullSets.
From Allard Require Import AllardGrassmann AllardVarifolds AllardCompactnessPlaneTilt.
From MK2 Require Import Section8TiltMeasures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayTangentQuadraticTilt.
Variables (R : realType) (n m : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation E := (R_n R n).
Local Notation GB := (grassmann_bundle R n m).
Local Notation G := (projection_grassmann R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variables (V : set GB -> \bar R) (t : X -> G) (a : X) (Q : nat).
Local Notation mu := (varifold_weight V).
Local Notation B r := (@metric_closed_ball R X a r).
Local Notation C := (@centered_closed_ball_relation R X).
Local Notation qtilt := (mk2_squared_tilt (t a) V).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation dev := (partial_distance_to (partial_function_total t) (t a)).
Local Notation nu := (measure_with_density mu dev).

Theorem mk2_9_6_finite_quadratic_tilt_at_lebesgue_point :
  is_varifold V -> (mu setT < +oo)%E -> is_borel_function t ->
  V = measure_pushforward (fun x : X => ((x,t x) : GB)) mu ->
  partial_function_graph (metric_density m mu) a (Q%:R:R)%:E ->
  measure_lebesgue_set mu C (partial_function_total t) a ->
  positive_radius_upper_limit (fun r => (qtilt (B r)/(r^+m)%:E)%E) = 0%E.
Proof.
move=> is_V finite_mu borel_t push_t density [P [at_a limit]].
have [measure_mu radon_mu] := allard_3_1 is_V.
have regular := radon_borel_regular measure_mu radon_mu.
have context := finite_euclidean_centered_derivation_context measure_mu regular finite_mu.
have t_measured := @sobolev_borel_total_measurable R X G mu measure_mu
  (@borel_regular_borel_measurable R X mu measure_mu regular) t borel_t.
have nonneg := @partial_distance_to_nonnegative R X G mu (partial_function_total t) (t a) measure_mu t_measured.
have measured := @measurable_partial_distance_to R X G mu (partial_function_total t) (t a) measure_mu t_measured.
have agree_P : P=t a := esym (at_a : t a = P).
rewrite agree_P in limit.
have law := measure_with_density_laws mu dev.
have equal_mean x S : C x S -> forall y,
    partial_function_graph (measure_mean_function mu dev) S y <->
    partial_function_graph (measure_ratio_function nu mu) S y.
  move=> [r [r0 ->]] y.
  have measured_B := @radon_compact_measurable R X mu measure_mu radon_mu (metric_closed_ball x r)
    (@euclidean_closed_metric_ball_compact R n x r).
  exact: nonnegative_mean_density_graph measure_mu law measured nonneg measured_B.
have derivative : partial_function_graph (measure_derivate nu mu C) a 0%E.
  exact: ((@covering_limit_graph_equivalent R X C _ _ equal_mean a 0%E).1 limit).
have [mean_limit _] := @centered_finite_derivate_radius_limits R X mu nu a 0
  (derivation_context_measure context) derivative.
pose J (x : X) : GB := (x,t x).
have inj_J : injective J by move=> x y; move/(congr1 pi).
have integral_bound r : (qtilt (B r) <= nu (B r))%E.
  pose f := real_total_integrand (mk2_squared_tilt_weight (t a)).
  have f_measured := @continuous_radon_density_measurable R GB V (varifold_measure is_V) (varifold_radon is_V)
    (mk2_squared_tilt_weight (t a)) (@mk2_squared_tilt_weight_continuous R n m (t a)).
  rewrite push_t in f_measured.
  have measured_f := measurable_function_pushforward_precompose inj_J f_measured.
  have f_nonnegative : measure_almost_everywhere mu (partial_extended_nonnegative_locus (partial_function_precompose J f)).
    apply: (@measure_almost_everywhere_mono R X mu measure_mu _ _ _
      (measure_almost_everywhere_true measure_mu))=> x _.
    by exists (mk2_squared_tilt_weight (t a) (J x))%:E; split; [rewrite real_total_integrand_graph|rewrite lee_fin /mk2_squared_tilt_weight sqr_ge0].
  have measured_B := @radon_compact_measurable R X mu measure_mu radon_mu (B r)
    (@euclidean_closed_metric_ball_compact R n a r).
  have inverse_B : J @^-1` (pi @^-1` B r) = B r by [].
  have transport := @nu_deformation_subset_pushforward_upper_integral R X GB mu measure_mu J f
    (pi @^-1` B r) (ltac:(by rewrite inverse_B)) measured_f f_nonnegative.
  rewrite /mk2_squared_tilt /measure_pushforward (measure_with_density_laws _ _) (law (B r)) push_t -/J -/f.
  rewrite transport inverse_B.
  rewrite /measure_subset_upper_integral.
  apply: (@measure_upper_integral_monotone R X mu measure_mu).
  apply: (@measure_almost_everywhere_mono R X mu measure_mu _ _ _
    (measure_almost_everywhere_true measure_mu))=> x _.
  case: (pselect (B r x))=> on_B.
  - pose gap := @euclidean_operator_norm R n n ((set_val (t x) : Hom E E)-set_val (t a)).
    have /andP[gap0 gap1] : 0 <= gap <= 1 := @allard_6_3_tilt_weight_range R n m (t a) (J x).
    have gapdist : gap <= mdist (t x) (t a).
      rewrite projection_grassmann_distanceE.
      exact: (@hom_space_operator_le R E E _ _ IP IP n _ (@coordinate_basisP R n) _).
    exists (gap^+2)%:E, (mdist (t x) (t a))%:E; split.
    + by rewrite partial_function_zero_extension_on // real_total_integrand_graph.
    split.
    + by rewrite partial_function_zero_extension_on //; exists (t x); split.
    rewrite lee_fin; apply: le_trans _ gapdist.
    have sq := @ler_wpM2l R gap gap0 gap 1 gap1.
    by rewrite mulr1 -expr2 in sq.
  by exists 0%E,0%E; split; [rewrite partial_function_zero_extension_off|split; [rewrite partial_function_zero_extension_off|rewrite lexx]].
pose quotient r := (qtilt (B r)/(r^+m)%:E)%E.
have nonnegative r : 0 < r -> (0 <= quotient r)%E.
  move=> r0; have [[_ _] [is_qtilt _]] := mk2_section8_tilt_radon (t a) is_V.
  apply: mule_ge0 (measure_nonnegative is_qtilt _) _.
  have p0 := exprn_gt0 m r0.
  by rewrite inver (gt_eqF p0) lee_fin invr_ge0 (ltW p0).
have eventual e : 0 < e -> exists d, 0 < d /\ forall r, 0 < r < d -> (quotient r <= e%:E)%E.
  move=> e0.
  pose A := (Q%:R+1)*omega.
  have q0 : (0:R) <= Q%:R by rewrite ler0n.
  have q1 : (0:R) < Q%:R+1 by lra.
  have A0 : 0 < A := mulr_gt0 q1 (@euclidean_unit_ball_volumeE R m).2.
  pose tol := e/A.
  have tol0 : 0 < tol := divr_gt0 e0 A0.
  have upper_mean : (positive_radius_upper_limit (fun r => (nu (B r)/mu (B r))%E) < tol%:E)%E.
    by rewrite mean_limit lte_fin.
  have upper_mass : (upper_metric_density m mu a < (Q%:R+1:R)%:E)%E by rewrite density.1 lte_fin ltrDl.
  have [d1 [d10 d_mean]] := (@positive_radius_upper_lt_iff R _ _).1 upper_mean.
  have [d2 [d20 d_mass]] := (@positive_radius_upper_lt_iff R _ _).1 upper_mass.
  exists (Num.min d1 d2); split; first by rewrite lt_min d10 d20.
  move=> r /andP[r0 small].
  move: small; rewrite lt_min=> /andP[r1 r2].
  have p0 := exprn_gt0 m r0.
  have mean := ltW (le_lt_trans (extended_real_sup_upper (ex_intro _ r (conj (andb_true_intro (conj r0 r1)) erefl))) d_mean).
  have dens := ltW (le_lt_trans (extended_real_sup_upper (ex_intro _ r (conj (andb_true_intro (conj r0 r2)) erefl))) d_mass).
  have cap := metric_ball_density_value_bound r0 dens.
  rewrite mulrA -/A in cap.
  have finite_B : mu (B r) \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)).
    exact: le_lt_trans cap (ltry _).
  case: (eqVneq (mu (B r)) 0%E)=> [mass_null|mass_nonzero].
  - have null := @measure_density_null_set R X mu nu measure_mu dev (B r) law mass_null.
    have bound := le_trans (integral_bound r) (ltac:(by rewrite null) : (nu (B r) <= 0)%E).
    apply: le_trans _ (ltW (ltac:(by rewrite lte_fin) : (0 < e%:E)%E)).
    by rewrite /quotient inver (gt_eqF p0) (lee_pdivrMr _ _ p0) mul0e.
  have mass0 : 0 < fine (mu (B r)).
    have positive : (0 < mu (B r))%E by rewrite lt_neqAle (measure_nonnegative measure_mu _) andbT eq_sym.
    by move: positive; rewrite -(fineK finite_B) lte_fin.
  rewrite -(fineK finite_B) in mean cap.
  move: mean; rewrite inver (gt_eqF mass0) (lee_pdivrMr _ _ mass0) -EFinM=> mean.
  have bound := le_trans (integral_bound r) mean.
  have last : tol*fine (mu (B r)) <= e*r^+m.
    have mass_cap : fine (mu (B r)) <= A*r^+m by move: cap; rewrite lee_fin.
    have scale : tol*(A*r^+m) = e*r^+m by rewrite /tol mulrA divfK ?gt_eqF.
    rewrite -scale.
    exact (@ler_wpM2l R tol (ltW tol0) _ _ mass_cap).
  rewrite /quotient inver (gt_eqF p0) (lee_pdivrMr _ _ p0) -EFinM.
  have converted : ((tol*fine (mu (B r)))%:E <= (e*r^+m)%:E)%E by rewrite lee_fin.
  exact (le_trans bound converted).
have at_most e (e0 : 0 < e) : (positive_radius_upper_limit quotient <= e%:E)%E.
  have [d [d0 bounds]] := eventual e e0.
  exact: (@positive_radius_upper_eventual_bound R quotient e%:E d d0 bounds).
apply/eqP; rewrite eq_le; apply/andP; split.
- case: (positive_radius_upper_limit quotient) at_most=> [x | |] cap.
  + rewrite lee_fin leNgt; apply/negP=> x0.
    have half0 : 0 < x/2 by rewrite divr_gt0 ?ltr0n.
    have compare : x <= x/2 by move: (cap _ half0); rewrite lee_fin.
    have strict : x/2 < x by rewrite ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
    by move: (lt_le_trans strict compare); rewrite ltxx.
  + by have impossible := cap 1 ltr01; move: impossible; rewrite (lt_geF (ltry _)).
  by rewrite leNye.
exact: le_trans (positive_radius_lower_nonnegative nonnegative) (positive_radius_limits_ordered quotient).
Qed.

End DecayTangentQuadraticTilt.
