(** Kolasiński, Lemma 9.14. Integrate the comparison between
    the nearest point and the point on the same projection fibre.
    The fibrewise tilt uses the half-cylinder and the distance
    integral uses the full cylinder. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology normedtype ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanHomOperator HomSpaceTopology NormMetricScaleContinuity RealMetricBackground TopologicalProductMaps
  OrthogonalMaps AdjointUP NormDifferentialUP
  EuclideanSubmanifoldUP MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureUpperIntegralNonnegative MeasureIntegralGraphEquivalence MeasureRestriction RestrictedIntegralIdentity RestrictedUpperIntegral
  MeasureSubsetIntegral MeasureDensity MeasurePushforward PartialFunctionUP PartialZeroExtension SummableRealFunctionUP
  ExtendedRealOrderTopology RealTotalCharacteristicBounds RadonMeasureUP RadonBorelRegularity ContinuousRadonDensity
  RadonWeightedPushforwardIntegral ExtendedPositivePower RealPower RealPowerHalfNatural.
From Federer1959 Require Import ReachDefinition PositiveReachClosed DistanceLipschitz NearestPointContinuity
  NearestPointDisplacements NearestDistanceGradient.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional
  AllardFiniteTangentProjector AllardFiniteMeanCurvature.
From MK2 Require Import HeightCurvatureBound HeightCylinderGeometry HeightCylinderIntegrals Section8FieldTiltMeasures
  DecayExcess DecaySetupScalars DecayComparisonTiltDistance DecayComparisonHeightTiltIntegral DecayComparisonGeometricTilt.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonHeightTiltCylinder.
Variables (R : realType) (n k : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X := (inner_metric_space (IP n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation N d := (inner_norm (IP d)).
Local Notation onorm := (@euclidean_operator_norm R n n).
Local Notation H := (Hom (E n) (E n)).
Local Notation integral mu u a := (is_measure_integral mu (real_total_integrand u) a).
Variable V : set GB -> \bar R.
Local Notation mu := (varifold_weight V).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (j : Hom (E k) (E n)).
Variables (w : E k -> E n) (Dw : E k -> Hom (E k) (E n)) (W : set X) (s : R).
Local Notation M := (w @` setT).
Local Notation C r := (@mk2_closed_cylinder R n k T (0:X) r r).
Local Notation A r := (pi @^-1` C r).
Local Notation distance := (@federer1959_distance R n M).
Local Notation nearest := (@federer1959_nearest_point R n M).
Local Notation tangent := (@allard_finite_tangent_projector R n k M).
Local Notation root a := (extended_positive_power a (1/2)).
Local Notation psi_weight := (fun z : GB => (onorm ((set_val z.2 : H)-tangent (w (p z.1))))^+2).
Local Notation psi := (fine (@mk2_9_8_normalised_excess R (s/2) k
  (measure_subset_upper_integral V (A (s/2)) (real_total_integrand psi_weight)))).
Local Notation beta := (fine (@mk2_9_8_normalised_excess R s k.+2
  (measure_subset_upper_integral mu (C s) (real_total_integrand (fun z => (fine (distance z))^+2))))).

Theorem mk2_9_14_height_controls_cylinder_graph_tilt :
  (0 < k < n)%N -> 0 < s -> @is_euclidean_submanifold R n k 2 M ->
  is_orthogonal_map (@euclidean_inner_product R k) (@euclidean_inner_product R n) (hom_as_linear j) ->
  is_adjoint (@euclidean_inner_product R k) (@euclidean_inner_product R n) (hom_as_linear j) (hom_as_linear p) ->
  cancel w p -> (forall x y, N n ((w x-j x)-(w y-j y)) <= (1/16)*N k (x-y)) ->
  (forall x, has_norm_differential (N k) (N n) setT w x (Dw x)) ->
  (forall x y, @euclidean_operator_norm R k n (Dw x-Dw y) <= (16*s)^-1*N k (x-y)) ->
  continuous (psi_weight : GB -> R^o) ->
  (@mk2_height_curvature_bound R n k M <= ((16*s)^-1)%:E)%E ->
  open W -> C s `<=` W -> is_varifold V -> is_stationary_in V W ->
  ((16*s)%:E <= @federer1959_reach R n M)%E ->
  (forall z, M z -> N k (p z) < 3*s/2 -> @allard_is_finite_mean_curvature R n k M z 0) ->
  (forall z, C s z -> [ /\ federer1959_unp M z,
    (distance z <= (17*s/16)%:E)%E & N k (p (nearest z)) < 3*s/2 ]) ->
  psi <= @mk2_9_2_height_tilt_constant R n k*beta.
Proof.
move=> dim s0 manifold is_j adjoint retract slope diff curvature continuous_psi K open_W included is_V
  stationary reach minimal near.
have measure_V := varifold_measure is_V.
have [measure_mu radon_mu] := allard_3_1 is_V.
have nonempty : M !=set0 by exists (w 0); exists 0.
have half_positive : 0 < s/2 by rewrite divr_gt0 ?ltr0n.
have half0 : 0 < (1/2:R) by rewrite divr_gt0 ?ltr0n.
have closed_graph : closed (M : set X).
  apply: federer1959_4_2_positive_reach_closed.
  exact: lt_le_trans (ltac:(by rewrite lte_fin mulr_gt0 ?ltr0n) : (0 < (16*s)%:E)%E) reach.
have finite_distance z := @federer1959_4_8_1_distance_finite R n M closed_graph nonempty z.
have compact_full := @mk2_closed_cylinder_compact R n k T (0:X) s s.
have compact_half := @mk2_closed_cylinder_compact R n k T (0:X) (s/2) (s/2).
have compact_bundle := @grassmann_bundle_point_proper R n k (C (s/2)) compact_half.
have measurable_full := radon_compact_measurable measure_mu radon_mu compact_full.
have measurable_half := radon_compact_measurable measure_V (varifold_radon is_V) compact_bundle.
have half_full : C (s/2) `<=` C s.
  exact: subset_trans (@mk2_cylinder_inner_to_outer R n k T (0:X) (s/2) half_positive)
    (ltac:(by rewrite [2*(s/2)]mulrC divfK ?pnatr_eq0; exact: interior_subset)).
have [g_mass [d_mass [I_g [I_d geometric]]]] := @mk2_9_14_geometric_tilt_on_half_cylinder R n k T p
  V M W s dim s0 nonempty manifold K open_W included is_V stationary reach minimal near.
pose f z := if `[<A (s/2) z>] then onorm ((set_val z.2 : H)-tangent (w (p z.1))) else 0.
pose g z := if `[<A (s/2) z>] then onorm ((set_val z.2 : H)-tangent (nearest z.1)) else 0.
pose d x := if `[<C s x>] then fine (distance x) else 0.
have f0 z : 0 <= f z by rewrite /f; case: asboolP=> _; [exact: hom_operator_norm_nonnegative|exact: lexx].
have g0 z : 0 <= g z by rewrite /g; case: asboolP=> _; [exact: hom_operator_norm_nonnegative|exact: lexx].
have d0 x : 0 <= d x by rewrite /d; case: asboolP=> _; [exact: federer1959_distance_fine_nonnegative|exact: lexx].
have d_square x : mk2_height_on_closed M (C s) x = (d x)^+2.
  by rewrite /mk2_height_on_closed /d; case: asboolP=> _; rewrite ?expr0n.
have g_square z : mk2_tilt_on_closed M (C (s/2)) z = (g z)^+2.
  by rewrite /mk2_tilt_on_closed /g; case: asboolP=> _; rewrite ?expr0n.
have mass_ge0 (I : choiceType) (nu : set I -> \bar R) u a :
    is_measure nu -> (forall x, 0 <= u x) -> integral nu u a -> (0 <= a)%E.
  move=> measure_nu u0 value.
  rewrite -(measure_upper_integral_unique (measure_upper_integral_specification _ _) value.2.1).
  exact: (@measure_upper_integral_nonnegative R I nu measure_nu _
    (@real_total_nonnegative_almost R I nu measure_nu u u0)).
have g_nonnegative : (0 <= g_mass)%E.
  apply: (mass_ge0 _ _ _ _ measure_V _ I_g)=> z; rewrite g_square; exact: sqr_ge0.
have d_nonnegative : (0 <= d_mass)%E.
  apply: (mass_ge0 _ _ _ _ measure_mu _ I_d)=> x; rewrite d_square; exact: sqr_ge0.
have d_finite : d_mass \is a fin_num.
  have size0 : 0 < 17*s/16 by rewrite divr_gt0 ?mulr_gt0 ?ltr0n.
  have bound := @real_total_integral_supported_upper_bound R X mu measure_mu (C s) _ _ _ measurable_full
    (exprn_gt0 2 size0) I_d.
  have on_cylinder x : C s x -> mk2_height_on_closed M (C s) x <= (17*s/16)^+2.
    move=> inside; have [_ below _] := near x inside.
    rewrite /mk2_height_on_closed (asboolT inside) (ler_sqr (federer1959_distance_fine_nonnegative _ _) (ltW size0)).
    by move: below; rewrite -(fineK (finite_distance x)) lee_fin.
  have ordered := bound on_cylinder
    (fun x outside => ltac:(by rewrite /mk2_height_on_closed (asboolF outside))).
  have finite_mu : mu (C s) \is a fin_num.
    rewrite (ge0_fin_numE (@measure_nonnegative R X mu measure_mu (C s))).
    exact: (@radon_compact_finite R X mu radon_mu (C s) compact_full).
  rewrite (ge0_fin_numE d_nonnegative); apply: le_lt_trans ordered _.
  by rewrite -(fineK finite_mu) -EFinM ltry.
have g_finite : g_mass \is a fin_num.
  rewrite (ge0_fin_numE g_nonnegative) -(extended_positive_power_finite_iff g_nonnegative half0).
  apply: le_lt_trans geometric _.
  by rewrite -(fineK d_finite) /extended_positive_power -EFinM ltry.
have re_root a : 0 <= a -> real_power a (1/2) = Num.sqrt a.
  move=> a0; case: (eqVneq a 0)=> [->|an].
  - by rewrite real_power_zero_base ?sqrtr0 // divf_neq0 ?oner_eq0 ?pnatr_eq0.
  by apply: real_power_positive_square_root; rewrite lt_def an a0.
pose t_mass := fine (measure_subset_upper_integral V (A (s/2)) (real_total_integrand psi_weight)).
have [I_f_restricted t0] := @mk2_restricted_field_integral R n k V is_V (C (s/2)) compact_half
  (psi_weight : GB -> R^o) continuous_psi (fun z => sqr_ge0 _).
rewrite (measure_with_density_laws V (real_total_integrand psi_weight) (A (s/2))) in I_f_restricted t0.
have value_t := measure_upper_integral_unique (measure_upper_integral_specification _ _) I_f_restricted.2.1.
rewrite (restricted_upper_integral_zero_extension measure_V (real_total_integrand psi_weight) measurable_half) in value_t.
change (measure_subset_upper_integral V (A (s/2)) (real_total_integrand psi_weight) = t_mass%:E) in value_t.
have I_f0 := (@restricted_integral_zero_extension_iff R GB V measure_V (A (s/2))
  (real_total_integrand psi_weight) t_mass%:E measurable_half).1 I_f_restricted.
have f_on (z : GB) : A (s/2) z -> (f z)^+2 = psi_weight z.
  by move=> hz; rewrite /f (asboolT hz).
have f_off (z : GB) : ~ A (s/2) z -> (f z)^+2 = 0.
  by move=> hz; rewrite /f (asboolF hz) expr0n.
have I_f : integral V (fun z => (f z)^+2) t_mass%:E.
  refine (@measure_integral_graph_equivalent R GB V
    (partial_function_zero_extension (0 : extended_real_line R) (A (s/2)) (real_total_integrand psi_weight))
    (real_total_integrand (fun z : GB => (f z)^+2)) t_mass%:E _ I_f0).
  move=> z a.
  case: (pselect (A (s/2) z))=> hz.
  - rewrite (@partial_function_zero_extension_on GB (extended_real_line R) 0 (A (s/2))
      (real_total_integrand psi_weight) z a hz).
    by rewrite !real_total_integrand_graph (f_on z hz).
  rewrite (@partial_function_zero_extension_off GB (extended_real_line R) 0 (A (s/2))
    (real_total_integrand psi_weight) z a hz) real_total_integrand_graph.
  by rewrite (f_off z hz); split=> equal; exact: esym equal.
have I_g' : integral V (fun z => (g z)^+2) (fine g_mass)%:E.
  rewrite fineK //.
  by apply: (measure_integral_graph_equivalent _ I_g)=> z a; rewrite !real_total_integrand_graph g_square.
have continuous_ambient_distance : continuous (fun x : X => fine (distance x) : real_line_metric R).
  apply: (@metric_fixed_lipschitz_continuous R X (real_line_metric R) _ 1 ler01)=> u v.
  rewrite real_line_metric_distanceE inner_metric_distanceE mul1r.
  exact: (@federer1959_4_8_1_distance_lipschitz R n M closed_graph nonempty u v).
have continuous_distance : continuous (fun z : GB => fine (distance z.1) : R^o).
  move=> z.
  exact: (continuous_comp (@grassmann_bundle_point_continuous R n k z) (continuous_ambient_distance z.1)).
have continuous_square : continuous (fun z : GB => (fine (distance z.1))^+2 : R^o).
  have -> : (fun z : GB => (fine (distance z.1))^+2 : R^o) =
      (fun z : GB => fine (distance z.1)*fine (distance z.1) : R^o).
    by apply: funext=> z; rewrite expr2.
  move=> z.
  exact: continuousM (continuous_distance z) (continuous_distance z).
have measurable_square := @continuous_radon_density_measurable R GB V measure_V (varifold_radon is_V)
  (fun z => (fine (distance z.1))^+2 : R^o) continuous_square.
have measurable_bundle_s := radon_compact_measurable measure_V (varifold_radon is_V)
  (@grassmann_bundle_point_proper R n k (C s) compact_full).
have [value [_ I_square]] := @mk2_height_square_restriction R GB V (fun z => fine (distance z.1))
  (A s) measure_V measurable_bundle_s measurable_square.
have I_square' : integral V (fun z => mk2_height_on_closed M (C s) (pi z)) value := I_square.
have I_bundle := (@real_total_pushforward_integral_iff R GB X V measure_V pi
  (mk2_height_on_closed M (C s)) I_square'.1 (fine d_mass)%:E).2 (ltac:(by rewrite fineK)).
have I_d' : integral V (fun z => (d z.1)^+2) (fine d_mass)%:E.
  by apply: (measure_integral_graph_equivalent _ I_bundle)=> z a; rewrite !real_total_integrand_graph d_square.
have height_identity : measure_subset_upper_integral mu (C s) (real_total_integrand (fun x => (fine (distance x))^+2)) = d_mass.
  apply: measure_upper_integral_unique (measure_upper_integral_specification _ _) _.
  have agree : forall x a, partial_function_graph (real_total_integrand (mk2_height_on_closed M (C s))) x a <->
    partial_function_graph (partial_function_zero_extension (0 : \bar R) (C s)
      (real_total_integrand (fun z => (fine (distance z))^+2))) x a.
    move=> x a; case: (pselect (C s x))=> hx.
    - rewrite (@partial_function_zero_extension_on X (extended_real_line R) 0 (C s) _ x a hx).
      by rewrite !real_total_integrand_graph /mk2_height_on_closed (asboolT hx).
    rewrite (@partial_function_zero_extension_off X (extended_real_line R) 0 (C s) _ x a hx).
    by rewrite real_total_integrand_graph /mk2_height_on_closed (asboolF hx); split=> equal; exact: esym equal.
  exact: (measure_integral_graph_equivalent agree I_d).2.1.
have compare z : f z <= g z+s^-1*d z.1.
  rewrite /f /g; case: asboolP=> hz.
  - have hC := half_full _ hz.
    rewrite /d (asboolT hC).
    have [unp_z _ _] := near z.1 hC.
    have gap := @mk2_9_14_tilt_gap_to_distance R n k w p j Dw s z.1 z.2 s0 manifold
      is_j adjoint retract slope diff curvature unp_z.
    rewrite ler_norml in gap.
    have lower := (andP gap).1.
    rewrite lerNl opprB lerBlDr in lower.
    by rewrite [onorm ((set_val z.2 : H)-tangent (nearest z.1)) + s^-1*fine (distance z.1)]addrC.
  rewrite add0r.
  have inv_s0 : 0 <= s^-1 by rewrite invr_ge0 ltW.
  exact: (mulr_ge0 inv_s0 (d0 z.1)).
rewrite value_t height_identity -(fineK d_finite).
apply: (@mk2_9_14_height_controls_graph_tilt_integral R GB V n k f g (fun z => d z.1)
  s t_mass (fine g_mass) (fine d_mass) measure_V s0 t0 (fine_ge0 g_nonnegative) (fine_ge0 d_nonnegative)
  f0 g0 (fun z => d0 z.1) I_f I_g' I_d' compare).
by move: geometric; rewrite -(fineK g_finite) -(fineK d_finite) /extended_positive_power !re_root
  ?fine_ge0 // -EFinM lee_fin.
Qed.

End ComparisonHeightTiltCylinder.
