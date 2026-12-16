(** Menne (2010), Lemma 3.2, pp. 379–380. Proof of the lower bound of the
    weight of the cone part from the compactness theorem Allard 6.4 and
    the description 3.1 of stationary integral varifolds with flat tangent
    planes. The proof is by contradiction. A counterexample with
    ε = 1/(j+1) is normalised by the similarity x ↦ (x − a)/r to a
    varifold in B_1(0) with a = 0 and r = 1; the tilt estimate passes to
    the normalised varifold through the integrals of compactly supported
    test functions. A subsequence of the planes T_j, of the parameters and
    of the varifolds converges (Allard 6.4); the limit is stationary, has
    tangent plane T almost everywhere, satisfies the density lower bounds
    and the cone bound, which contradicts 3.1.

    Divergence: Menne rotates every T_j onto one fixed plane T. Here a
    subsequence of T_j converges to T in G(n+m, n) instead, and the cone
    and plane conditions are passed to the limit by
    [menne_moving_plane_cone_containment] and [menne_limit_fixed_plane];
    no rotation of varifolds is needed. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets cardinality
  functions reals constructive_ereal ereal topology normedtype sequences realfun ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  InnerMetric InnerNorm RealNormUP HilbertFormCompactness Hom MetricClosedBalls
  CoveringFamilyUP MeasureUP MeasureBasic MeasurePushforward RadonMeasureUP
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness MeasureUpperIntegralMonotone
  MeasureSubsetIntegral MeasureDensity MeasureDensityUP MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP PartialZeroExtension PartialExtendedOrderLoci SummableRealFunctionUP
  CompactSupportFunctionUP MetricSubsetBackground HomeomorphismUP EuclideanBallVolume
  ExtendedPositivePower RealPower RealPowerNaturalHausdorff NormMetricScaleContinuity
  RealMetricBackground MetricPairDistance EuclideanClosedBallCompact CompactSupportFunctionLattice
  DaniellSpacePushforward EquivariantPushforward FunctionLatticeUP CompactOpenContentUP
  MonotoneDaniellIntegralUP MeasureSplit CompactMaximum MeasureSupport FlatCompactnessFilters.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology
  AllardImageVarifoldMaps
  AllardRadialTranslation AllardLocalVarifolds AllardLocalFirstVariation
  AllardCompactnessStatement AllardLocalVarifoldSimilarity.
From Menne2010 Require Import MultilayerStatements ConeLowerBoundStatement ConeLowerBoundLimits
  MovingOpenMass CentralPlaneConeContradiction FlatLayerLocalVarifold.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TiltBound.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R (n + m)).
Local Notation P := (@euclidean_inner_productP R (n + m)).
Local Notation X := (inner_metric_space P).
Local Notation GB := (grassmann_bundle R (n + m) n).
Local Notation pi := (@grassmann_bundle_point R (n + m) n).
Local Notation G := (projection_grassmann R (n + m) n).
Local Notation L W := (@metric_subset R GB (pi @^-1` W)).
Local Notation KL W := (@compactly_supported_continuous_functions R (L W)).

Lemma menne_tilt_weightE (T : G) (z : GB) : menne_tilt_weight T z = mdist T z.2.
Proof. by rewrite /menne_tilt_weight -projection_grassmann_distanceE metric_sym. Qed.

Lemma menne_plane_distance_continuous (T : G) (W : set X) :
  continuous (fun w : L W => (mdist T (set_val w).2 : real_line_metric R)).
Proof.
have continuous_distance : continuous (fun S : G => (mdist T S : real_line_metric R)).
  apply: (@metric_fixed_lipschitz_continuous R _ (real_line_metric R) _ 1 ler01)=> S S'.
  rewrite real_line_metric_distanceE mul1r.
  by have bound := metric_pair_distance_change_bound T S T S'; rewrite mdistxx add0r in bound.
move=> w.
have plane_w := continuous_comp
  (@metric_subset_inclusion_continuous R GB (pi @^-1` W) w)
  (@grassmann_bundle_plane_continuous R (n + m) n (set_val w)).
exact: continuous_comp plane_w (continuous_distance (set_val w).2).
Qed.

Lemma menne_tilt_product_compact (T : G) (W : set X) (F : L W -> R) :
  KL W F -> KL W (fun w => F w * mdist T (set_val w).2).
Proof.
move=> compact_F; pose tilt (w : L W) : R := mdist T (set_val w).2; split.
- move=> w; exact: (@continuousM R (L W) F tilt w (compact_F.1 w)
    (@menne_plane_distance_continuous T W w)).
- apply: (@compact_support_unary_operation R (L W) F _ compact_F.2).
  by move=> w ->; rewrite mul0r.
Qed.

(** Source for [menne_local_tilt_radon_bound]: Menne (2010), p. 380: for
    f ∈ K(G_n(W)) with 0 ≤ f ≤ 1, ∫ f(x, S) |S − T| dV(x, S) is at most
    ∫_W |T_x μ − T| dμ(x), the tilt of V in W. Supporting lemma. *)
Lemma menne_local_tilt_radon_bound (T : G) (W : set X) (V : set (L W) -> \bar R)
    (F : L W -> R) :
  @allard_local_varifold R (n + m) n W V -> KL W F -> (forall w, 0 <= F w <= 1) ->
  ((radon_value V (fun w => F w * mdist T (set_val w).2))%:E <=
    menne_local_tilt T V W)%E.
Proof.
move=> [measure_V radon_V] compact_F F_unit.
pose phi (w : L W) := F w * mdist T (set_val w).2.
have compact_phi : KL W phi := @menne_tilt_product_compact T W F compact_F.
pose Phi (z : GB) : R :=
  match pselect ((pi @^-1` W) z) with
  | left inside => phi (@SigSub GB _ (pi @^-1` W) z (mem_set inside))
  | right _ => 0
  end.
have Phi_inc w : Phi (set_val w) = phi w.
  rewrite /Phi; case: pselect=> [inside|outside].
    by congr phi; exact: allard_metric_subset_eq.
  by have W_w : (pi @^-1` W) (set_val w) := set_valP w; case: (outside W_w).
have injective_inc : injective (set_val : L W -> GB).
  by move=> w w'; exact: allard_metric_subset_eq.
pose M := @allard_local_to_ambient R (n + m) n W V.
have measure_M : is_measure M := measure_pushforward_is_measure set_val measure_V.
have integral : is_measure_integral M (real_total_integrand Phi) (radon_value V phi)%:E.
  apply: (@allard_injective_pushforward_integral R (L W) GB V set_val Phi _ measure_V
    injective_inc).2.
  have -> : (fun w : L W => Phi (set_val w)) = phi by apply: funext=> w; exact: Phi_inc.
  exact (radon_value_integral measure_V radon_V compact_phi).
have upper := measure_upper_integral_unique integral.2.1
  (measure_upper_integral_specification M (real_total_integrand Phi)).
rewrite /= -/phi upper /menne_local_tilt /menne_tilt_measure /measure_pushforward -/M.
rewrite (measure_with_density_laws M) /measure_subset_upper_integral.
apply: (measure_upper_integral_monotone measure_M).
apply: (measure_almost_everywhere_mono measure_M _ (measure_almost_everywhere_true measure_M)).
move=> z _; rewrite /partial_extended_le_locus /=.
have tilt_nonnegative : 0 <= menne_tilt_weight T z.
  by rewrite menne_tilt_weightE mdist_ge0.
case: (pselect ((pi @^-1` W) z))=> inside.
- exists (Phi z)%:E, (menne_tilt_weight T z)%:E; split.
    by apply/real_total_integrand_graph.
  split.
    by apply/partial_function_zero_extension_graph; left; split=> //;
      exact/real_total_integrand_graph.
  rewrite lee_fin /Phi; case: pselect=> [inside'|]; last by [].
  rewrite /phi menne_tilt_weightE /=.
  have [F0 F1] := andP (F_unit (@SigSub GB _ (pi @^-1` W) z (mem_set inside'))).
  by rewrite ler_piMl // mdist_ge0.
- exists (Phi z)%:E, 0%E; split.
    by apply/real_total_integrand_graph.
  split.
    by apply/partial_function_zero_extension_graph; right.
  by rewrite lee_fin /Phi; case: pselect.
Qed.

End TiltBound.

Section PowerScaling.
Variable R : realType.

Lemma menne_power_scaling (k : nat) (x r : R) :
  (0 < k)%N -> 0 <= x -> 0 < r ->
  real_power (x * r ^+ k) (1 - k%:R^-1) = real_power x (1 - k%:R^-1) * r ^+ k.-1.
Proof.
case: k=> [//|k] _ x0 r0.
rewrite real_power_product ?exprn_ge0 ?(ltW r0) //=.
suff -> : real_power (r ^+ k.+1) (1 - k.+1%:R^-1) = r ^+ k by [].
case: k=> [|k].
  by rewrite mulr1n invr1 subrr real_power_zero_exponent expr0.
have exponent_positive : 0 < 1 - k.+2%:R^-1 :> R.
  by rewrite subr_gt0 invf_lt1 ?ltr0n // ltr1n.
rewrite -[r ^+ k.+2](@real_power_natural_exponent R r k.+2 (ltW r0)).
rewrite real_power_positive_iterate ?ltr0n ?(ltW r0) //.
have -> : k.+2%:R * (1 - k.+2%:R^-1) = k.+1%:R :> R.
  by rewrite mulrBr mulr1 mulfV ?pnatr_eq0 // mulrSr addrK.
by rewrite real_power_natural_exponent // (ltW r0).
Qed.

Lemma menne_power_monotone (k : nat) (x y : R) :
  (0 < k)%N -> 0 <= x -> x <= y ->
  real_power x (1 - k%:R^-1) <= real_power y (1 - k%:R^-1).
Proof.
case: k=> [//|k] _ x0 xy.
case: k=> [|k].
  by rewrite mulr1n invr1 subrr !real_power_zero_exponent.
have exponent_positive : 0 < 1 - k.+2%:R^-1 :> R.
  by rewrite subr_gt0 invf_lt1 ?ltr0n // ltr1n.
have := @extended_positive_power_monotone R x%:E y%:E _ x0 xy exponent_positive.
by rewrite /= lee_fin.
Qed.

Lemma menne_scale_identity (k : nat) (c r : R) :
  (0 < k)%N -> c * r = 1 -> c != 0 -> c ^+ k / c * r ^+ k.-1 = 1.
Proof.
case: k=> [//|k] _ cr c0 /=.
by rewrite exprSr mulfK // -exprMn cr expr1n.
Qed.

Lemma menne_power_cvg (u : nat -> R) (a : R) (k : nat) :
  (fun i => (u i : R^o)) @ \oo --> a -> (fun i => (u i ^+ k : R^o)) @ \oo --> a ^+ k.
Proof.
move=> converges; elim: k=> [|k ih].
  rewrite expr0; under eq_fun do rewrite expr0; exact: cvg_cst.
under eq_fun do rewrite exprS; rewrite exprS; exact: cvgM.
Qed.

End PowerScaling.

Section Normalisation.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R (n + m)).
Local Notation P := (@euclidean_inner_productP R (n + m)).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation GB := (grassmann_bundle R (n + m) n).
Local Notation pi := (@grassmann_bundle_point R (n + m) n).
Local Notation G := (projection_grassmann R (n + m) n).
Local Notation L W := (@metric_subset R GB (pi @^-1` W)).
Local Notation KL W := (@compactly_supported_continuous_functions R (L W)).
Local Notation omega := (euclidean_unit_ball_volume R n).
Local Notation B1 := (metric_open_ball (0 : X) 1).
Local Notation weight W V := (@local_varifold_weight R (n + m) n W V).
Local Notation variation W V := (@allard_local_total_first_variation R (n + m) n W V).

(** Source for [menne_3_2_normalised]: the normalised data in the proof of
    Menne (2010), 3.2, p. 380, with a = 0 and r = 1: an integral varifold
    V in B_1(0), a plane T, an offset d, a radius t and a centre ζ with
    the hypotheses of 3.2 and the failure of its conclusion; the tilt
    hypothesis is tested with f ∈ K(G_n(B_1(0))), 0 ≤ f ≤ 1. Definition. *)
Definition menne_3_2_normalised (delta s M epsilon : R) (T : G) (d t : R) (zeta : X)
    (V : set (L B1) -> \bar R) : Prop :=
  [/\ @is_local_integral_varifold R (n + m) n B1 V,
    (variation B1 V B1 <= (epsilon * real_power (M * omega) (1 - n%:R^-1))%:E)%E,
    (weight B1 V B1 <= (M * omega)%:E)%E,
    (forall F, KL B1 F -> (forall w, 0 <= F w <= 1) ->
      radon_value V (fun w => F w * mdist T (set_val w).2) <= epsilon * (M * omega)) &
    [/\ forall rho, 0 < rho < 1 ->
          ((delta * omega * rho ^+ n)%:E <= weight B1 V (metric_closed_ball (0%R : X) rho))%E,
      (weight B1 V (menne_cone_part T s (0%R : X) zeta t) < ((1 - delta) * omega * t ^+ n)%:E)%E,
      [/\ 0 <= d, 0 < t, Num.max d 1 <= M * t, d + t <= 1 &
        metric_closed_ball (0%R : X) d zeta] &
      (set_val T : Hom E E) zeta = zeta]].

(** Source for [menne_3_2_normalisation]: Menne (2010), p. 380: the
    similarity x ↦ (x − a)/r maps a counterexample to 3.2 in B_r(a) to
    normalised data in B_1(0), by Allard 3.2(2), 4.12(1) and 4.2. Proof
    step. *)
Lemma menne_3_2_normalisation (delta s M epsilon : R) (a : X) (r : R) (T : G) (d t : R)
    (zeta : E) (V : set (L (metric_open_ball a r)) -> \bar R) :
  (0 < n)%N -> 0 <= M -> 0 < epsilon -> 0 < r -> 0 <= d -> 0 < t ->
  Num.max d r <= M * t -> N zeta <= d -> (set_val T : Hom E E) zeta = zeta -> d + t <= r ->
  is_local_integral_varifold V ->
  (variation (metric_open_ball a r) V (metric_open_ball a r) <=
    epsilon%:E * extended_positive_power (weight _ V (metric_open_ball a r)) (1 - n%:R^-1))%E ->
  (weight _ V (metric_open_ball a r) <= (M * omega * r ^+ n)%:E)%E ->
  (menne_local_tilt T V (metric_open_ball a r) <=
    epsilon%:E * weight _ V (metric_open_ball a r))%E ->
  (forall rho, 0 < rho < r ->
    ((delta * omega * rho ^+ n)%:E <= weight _ V (metric_closed_ball a rho))%E) ->
  (weight _ V (menne_cone_part T s a (a + zeta)%R t) < ((1 - delta) * omega * t ^+ n)%:E)%E ->
  exists (d' t' : R) (zeta' : X) (V' : set (L B1) -> \bar R),
    menne_3_2_normalised delta s M epsilon T d' t' zeta' V'.
Proof.
move=> positive_n M0 epsilon0 r0 d0 t0 max_dr zeta_d fixed_zeta sum_dt integral_V
  variation_V mass_V tilt_V balls_V cone_V.
pose W := metric_open_ball a r.
pose mu := weight W V.
have [is_V _] := integral_V.
have [measure_V radon_V] := is_V.
pose c := r^-1.
have c0 : 0 < c by rewrite invr_gt0.
have c_neq0 : c != 0 by rewrite gt_eqF.
have cr : c * r = 1 by rewrite mulVf ?gt_eqF.
have cr_n : c ^+ n * r ^+ n = 1 by rewrite -exprMn cr expr1n.
pose f := allard_similarity c a.
have f_a : f a = 0 by rewrite /f /allard_similarity subrr scaler0.
have distance (x y : X) : mdist (f x : X) (f y : X) = c * mdist x y :=
  allard_similarity_distance a c0 x y.
have scale_lt (u v : R) : (c * u < v) = (u < r * v).
  by rewrite -(ltr_pM2l r0) mulrA (mulrC r c) cr mul1r.
have scale_le (u v : R) : (c * u <= v) = (u <= r * v).
  by rewrite -(ler_pM2l r0) mulrA (mulrC r c) cr mul1r.
have norm_scale (v : E) : N (c *: v) = c * N v.
  by rewrite (real_seminorm_scale (inner_norm_real_norm P).1) gtr0_norm.
have plane_scale (v : E) : (set_val T : Hom E E) (c *: v) = c *: (set_val T : Hom E E) v.
  by rewrite -!hom_as_linearE linearZ.
have image_U (x : X) : B1 (f x) <-> W x.
  rewrite /W /metric_open_ball /= -f_a distance scale_lt mulr1; exact: iff_refl.
have open_B1 : open B1 := metric_open_ball_open (0 : X) 1.
have pre_B1 : f @^-1` B1 = W by apply/seteqP; split=> x /image_U.
pose V' := allard_local_similarity image_U V.
have weight_V' A : weight B1 V' A = ((c ^+ n)%:E * mu (f @^-1` A))%E :=
  allard_local_similarity_weight image_U V A.
have power_positive : 0 < c ^+ n := exprn_gt0 n c0.
exists (c * d), (c * t), (c *: zeta), V'; split.
- exact: (allard_local_similarity_integral c0 image_U open_B1 integral_V).
- apply: le_trans (allard_local_similarity_variation c0 image_U open_B1 is_V open_B1) _.
  rewrite pre_B1.
  have mu_nonnegative : (0 <= mu W)%E := measure_nonnegative measure_V _.
  have mu_finite : mu W \is a fin_num.
    by rewrite ge0_fin_numE // (le_lt_trans mass_V) ?ltry.
  have mu_real := fineK mu_finite.
  set w := fine (mu W) in mu_real.
  have mass_W : (mu W <= (M * omega * r ^+ n)%:E)%E := mass_V.
  have variation_W : (variation W V W <=
      epsilon%:E * extended_positive_power (mu W) (1 - n%:R^-1))%E := variation_V.
  rewrite -mu_real /= in variation_W mass_W mu_nonnegative.
  rewrite lee_fin in mass_W mu_nonnegative.
  have power_bound := menne_power_monotone positive_n mu_nonnegative mass_W.
  rewrite menne_power_scaling ?mulr_ge0 ?(ltW (@euclidean_unit_ball_volumeE R n).2) //
    in power_bound.
  have quotient_nonnegative : 0 <= c ^+ n / c by rewrite divr_ge0 ?ltW.
  apply: le_trans (lee_wpmul2l _ variation_W) _; first by rewrite lee_fin.
  rewrite -!EFinM lee_fin.
  apply: le_trans (ler_wpM2l quotient_nonnegative (ler_wpM2l (ltW epsilon0) power_bound)) _.
  have -> : c ^+ n / c * (epsilon * (real_power (M * omega) (1 - n%:R^-1) * r ^+ n.-1)) =
      epsilon * real_power (M * omega) (1 - n%:R^-1) * (c ^+ n / c * r ^+ n.-1) by ring.
  by rewrite menne_scale_identity // mulr1.
- rewrite weight_V' pre_B1.
  apply: le_trans (lee_wpmul2l _ mass_V) _; first by rewrite lee_fin ltW.
  rewrite -EFinM lee_fin.
  have -> : c ^+ n * (M * omega * r ^+ n) = M * omega * (c ^+ n * r ^+ n) by ring.
  by rewrite cr_n mulr1.
- move=> F compact_F F_unit.
  have homeomorphism := allard_local_similarity_homeomorphism n c0 image_U.
  have compact_product := @menne_tilt_product_compact R n m T B1 F compact_F.
  rewrite (allard_local_similarity_radon_value c0 image_U is_V compact_product).
  pose h := @allard_local_similarity_map R (n + m) n c a W B1 image_U.
  have compact_Fh : KL W (F \o h).
    exact: (@compactly_supported_compose R (L W) (L B1) h
      (homeomorphism_continuous homeomorphism)
      (homeomorphism_with_inverse_proper homeomorphism) F compact_F).
  have same : (fun w => F w * mdist T (set_val w).2) \o h =
      (fun w => (F \o h) w * mdist T (set_val w).2) by [].
  rewrite same.
  have bound := @menne_local_tilt_radon_bound R n m T W V (F \o h) is_V compact_Fh
    (fun w => F_unit (h w)).
  have tilt_mass := le_trans bound
    (le_trans tilt_V (lee_wpmul2l (ltW epsilon0 : (0 <= epsilon%:E)%E) mass_V)).
  rewrite -EFinM lee_fin in tilt_mass.
  apply: le_trans (ler_wpM2l (ltW power_positive) tilt_mass) _.
  have -> : c ^+ n * (epsilon * (M * omega * r ^+ n)) =
      epsilon * (M * omega) * (c ^+ n * r ^+ n) by ring.
  by rewrite cr_n mulr1.
- split.
  + move=> rho /andP[rho0 rho1].
    rewrite weight_V'.
    have pre_ball : f @^-1` metric_closed_ball (0 : X) rho = metric_closed_ball a (r * rho).
      apply/seteqP; split=> y; rewrite /metric_closed_ball /= -f_a distance scale_le;
        exact: id.
    rewrite pre_ball.
    have r_rho : 0 < r * rho < r by rewrite mulr_gt0 //= -[X in _ < X]mulr1 ltr_pM2l.
    apply: le_trans (lee_wpmul2l _ (balls_V _ r_rho)); last by rewrite lee_fin ltW.
    rewrite -EFinM lee_fin.
    have -> : c ^+ n * (delta * omega * (r * rho) ^+ n) =
        delta * omega * rho ^+ n * (c ^+ n * r ^+ n) by rewrite exprMn; ring.
    by rewrite cr_n mulr1.
  + rewrite weight_V'.
    have centre : c *: zeta = f (a + zeta).
      by rewrite /f /allard_similarity addrAC subrr add0r.
    have pre_cone : f @^-1` menne_cone_part T s 0 (c *: zeta) (c * t) =
        menne_cone_part T s a (a + zeta) t.
      apply/seteqP; split=> y; rewrite /menne_cone_part /= !subr0 centre distance
        ltr_pM2l // /f /allard_similarity plane_scale !norm_scale mulrCA ltr_pM2l //;
        exact: id.
    rewrite pre_cone.
    apply: (@lt_le_trans _ _ ((c ^+ n)%:E * ((1 - delta) * omega * t ^+ n)%:E)%E).
      by rewrite lte_pmul2l ?lte_fin.
    rewrite -EFinM lee_fin.
    have -> : c ^+ n * ((1 - delta) * omega * t ^+ n) = (1 - delta) * omega * (c * t) ^+ n.
      by rewrite exprMn; ring.
    by [].
  + have cd0 : 0 <= c * d := mulr_ge0 (ltW c0) d0.
    have ct0 : 0 < c * t := mulr_gt0 c0 t0.
    split=> //.
    * by rewrite -cr -(maxr_pMr _ _ (ltW c0)) mulrCA ler_pM2l.
    * by rewrite -mulrDr -cr ler_pM2l.
    * rewrite /metric_closed_ball /= inner_metric_distanceE sub0r inner_normN norm_scale.
      by rewrite ler_pM2l.
  + by rewrite plane_scale fixed_zeta.
Qed.

End Normalisation.

Section ContradictionArgument.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R (n + m)).
Local Notation P := (@euclidean_inner_productP R (n + m)).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation GB := (grassmann_bundle R (n + m) n).
Local Notation pi := (@grassmann_bundle_point R (n + m) n).
Local Notation G := (projection_grassmann R (n + m) n).
Local Notation L W := (@metric_subset R GB (pi @^-1` W)).
Local Notation KL W := (@compactly_supported_continuous_functions R (L W)).
Local Notation omega := (euclidean_unit_ball_volume R n).
Local Notation B1 := (metric_open_ball (0 : X) 1).
Local Notation weight W V := (@local_varifold_weight R (n + m) n W V).
Local Notation variation W V := (@allard_local_total_first_variation R (n + m) n W V).
Local Notation K0 M := (real_power (M * omega) (1 - n%:R^-1)).

Lemma menne_grassmann_distance_cvg (T_j : nat -> G) (T : G) :
  T_j @ \oo --> T -> (fun j => (mdist T (T_j j) : R^o)) @ \oo --> 0.
Proof.
move=> converges; apply/cvgrPdist_lt=> e e0.
apply: filterS ((cvg_ballP _ _).1 converges e e0)=> j.
by rewrite ballEmdist /= sub0r normrN ger0_norm ?mdist_ge0.
Qed.

Lemma menne_local_point_continuous (W : set X) : continuous (fun w : L W => (set_val w).1).
Proof.
move=> w; exact: continuous_comp
  (@metric_subset_inclusion_continuous R GB (pi @^-1` W) w)
  (@grassmann_bundle_point_continuous R (n + m) n (set_val w)).
Qed.

Lemma menne_cone_part_open (T : G) (s : R) (z : X) (t : R) :
  open (menne_cone_part T s 0 z t).
Proof.
have -> : menne_cone_part T s 0 z t =
    [set y | mdist z y < t] `&` [set y : X | s * N y < N ((set_val T : Hom E E) y)].
  by apply/seteqP; split=> y; rewrite /menne_cone_part /= subr0.
have open_plane : open [set y : X | s * N y < N ((set_val T : Hom E E) y)].
  exact: menne_plane_cone_open.
exact: openI (metric_open_ball_open z t) open_plane.
Qed.

Lemma menne_local_preimage_open (W A : set X) :
  open A -> open (set_val @^-1` (pi @^-1` A) : set (L W)).
Proof.
move=> open_A.
exact: (continuousP _).1 (@menne_local_point_continuous W) A open_A.
Qed.

(** Source for [menne_moving_tilt_bound]: Menne (2010), p. 380: if
    ∫ f(x, S) |S − T'| dV(x, S) ≤ e for f ∈ K(G_n(B_1(0))), 0 ≤ f ≤ 1, then
    ∫ f(x, S) |S − T| dV(x, S) ≤ e + |T − T'| ‖V‖(B_1(0)). Supporting
    lemma. *)
Lemma menne_moving_tilt_bound (T T' : G) (V : set (L B1) -> \bar R) (e b : R)
    (f : L B1 -> R) :
  @allard_local_varifold R (n + m) n B1 V -> (weight B1 V B1 <= b%:E)%E ->
  (forall F, KL B1 F -> (forall w, 0 <= F w <= 1) ->
    radon_value V (fun w => F w * mdist T' (set_val w).2) <= e) ->
  is_compact_open_test_function setT f ->
  radon_value V (fun w => f w * mdist T (set_val w).2) <= e + mdist T T' * b.
Proof.
move=> [measure_V radon_V] mass_V tilt_V [compact_f [unit_f _]].
have lattice := @compactly_supported_continuous_functions_lattice R (L B1).
have compact_T := @menne_tilt_product_compact R n m T B1 f compact_f.
have compact_T' := @menne_tilt_product_compact R n m T' B1 f compact_f.
have compact_scaled := function_lattice_scale lattice (mdist_ge0 T T') compact_f.
have compact_sum := function_lattice_add lattice compact_T' compact_scaled.
have Daniell := radon_value_daniell measure_V radon_V.
apply: le_trans (monotone_daniell_integral_monotone Daniell compact_T compact_sum _) _.
  move=> w; have [f0 _] := andP (unit_f w).
  rewrite (mulrC (mdist T T')) -mulrDr ler_wpM2l // addrC.
  exact: metric_triangle.
rewrite (radon_value_add measure_V radon_V compact_T' compact_scaled).
rewrite (radon_value_scale _ measure_V radon_V compact_f).
apply: lerD; first exact: tilt_V.
apply: ler_wpM2l; first exact: mdist_ge0.
have := @radon_value_le_measure R (L B1) V measure_V radon_V f setT 1 compact_f
  (measure_measurable_whole measure_V) ler01 (fun w => (andP (unit_f w)).2)
  (fun w outside => False_ind _ (outside I)).
rewrite mul1e=> bound.
have whole : set_val @^-1` (pi @^-1` B1) = [set: L B1].
  by apply/seteqP; split=> w // _; exact: set_valP w.
have mass_whole : (V [set: L B1] <= b%:E)%E by rewrite -whole; exact: mass_V.
by have := le_trans bound mass_whole; rewrite lee_fin.
Qed.

Variables (delta s M : R).
Hypotheses (positive_n : (0 < n)%N) (delta01 : 0 < delta < 1) (s01 : 0 <= s < 1)
  (M0 : 0 <= M).
Hypothesis compactness : @allard_6_4_statement R (n + m) n.

(** Source for [menne_3_2_contradiction]: Menne (2010), proof of 3.2,
    p. 380: there is no sequence of normalised counterexamples with
    ε_j → 0. A subsequence of the planes, parameters and varifolds
    converges (Allard 6.4); the limit V is stationary in B_1(0) with
    T_x‖V‖ = T for ‖V‖ almost all x, so 3.1 applies, while the density and
    cone bounds pass to the limit. Proof step. *)
Theorem menne_3_2_contradiction (T_ : nat -> G) (d_ t_ : nat -> R) (z_ : nat -> X)
    (V_ : nat -> set (L B1) -> \bar R) (e_ : nat -> R) :
  (forall j, 0 < e_ j <= 1) -> e_ @ \oo --> 0 ->
  (forall j, menne_3_2_normalised delta s M (e_ j) (T_ j) (d_ j) (t_ j) (z_ j) (V_ j)) ->
  False.
Proof.
move=> e_bounds e_zero normalised.
have [delta0 _] := andP delta01.
have [_ s1] := andP s01.
have omega0 : 0 < omega := (@euclidean_unit_ball_volumeE R n).2.
have K0_nonnegative : 0 <= K0 M := real_power_nonnegative _ _.
have open_B1 : open B1 := metric_open_ball_open (0 : X) 1.
have locally_compact := @allard_local_bundle_locally_compact R (n + m) n B1 open_B1.
have is_V j : @allard_local_varifold R (n + m) n B1 (V_ j).
  by have [[is_Vj _] _ _ _ _] := normalised j.
have [j1 [T0 [increasing1 _ converges1]]] :=
  @metric_compact_sequence_member R G setT T_ (@projection_grassmann_compact R (n + m) n)
    (fun _ => I).
have bounds1 i : [/\ 0 <= d_ (j1 i), 0 < t_ (j1 i), Num.max (d_ (j1 i)) 1 <= M * t_ (j1 i),
    d_ (j1 i) + t_ (j1 i) <= 1 & metric_closed_ball (0 : X) (d_ (j1 i)) (z_ (j1 i))].
  by have [_ _ _ _ [_ _ parameters _]] := normalised (j1 i).
have [j2 [d0 [t0 [z0 [increasing2 converges_d converges_t converges_z
    [d00 t00 _ sum0 ball0]]]]]] :=
  @menne_moving_parameter_compactness R (n + m) M (fun i => d_ (j1 i)) (fun i => t_ (j1 i))
    (fun i => z_ (j1 i)) bounds1.
pose Mi := M * omega + K0 M.
have Mi_nonnegative : 0 <= Mi by rewrite addr_ge0 // mulr_ge0 // ltW.
have members i : @allard_6_4_set R (n + m) n B1 (fun _ => B1) (fun _ => Mi) (V_ (j1 (j2 i))).
  have [integral variation_bound mass _ _] := normalised (j1 (j2 i)).
  split=> // _.
  apply: le_trans (leeD mass variation_bound) _.
  rewrite -EFinD lee_fin lerD2l.
  have [_ e1] := andP (e_bounds (j1 (j2 i))).
  exact: ler_piMl.
have cover : B1 = \bigcup_(i in [set: nat]) (fun _ => B1) i.
  by rewrite bigcup_const //; exists 0.
have [j3 [W [increasing3 [integral_W _] _ converges_W]]] :=
  @allard_6_4_sequential R (n + m) n compactness B1 (fun _ => B1) (fun _ => Mi) open_B1
    (fun _ => open_B1) (fun _ _ h => h) cover (fun _ => Mi_nonnegative) _ members.
have is_W := integral_W.1.
have [measure_W radon_W] := is_W.
pose nu i := j1 (j2 (j3 i)).
have diverge3 := menne_increasing_cvg increasing3.
have diverge23 := cvg_comp j3 j2 diverge3 (menne_increasing_cvg increasing2).
have diverge := cvg_comp (j2 \o j3) j1 diverge23 (menne_increasing_cvg increasing1).
have converges_T : (fun i => T_ (nu i)) @ \oo --> T0 :=
  cvg_comp (j2 \o j3) (fun i => T_ (j1 i)) diverge23 converges1.
have converges_d' : (fun i => (d_ (nu i) : R^o)) @ \oo --> d0 :=
  cvg_comp j3 (fun i => (d_ (j1 (j2 i)) : R^o)) diverge3 converges_d.
have converges_t' : (fun i => (t_ (nu i) : R^o)) @ \oo --> t0 :=
  cvg_comp j3 (fun i => (t_ (j1 (j2 i)) : R^o)) diverge3 converges_t.
have converges_z' : (fun i => z_ (nu i)) @ \oo --> z0 :=
  cvg_comp j3 (fun i => z_ (j1 (j2 i))) diverge3 converges_z.
have converges_e : (fun i => (e_ (nu i) : R^o)) @ \oo --> 0 :=
  cvg_comp nu (fun j => (e_ j : R^o)) diverge e_zero.
have converges_V : forall f, KL B1 f ->
    (fun i => radon_value (V_ (nu i)) f) @ \oo --> radon_value W f := converges_W.
have stationary : variation B1 W B1 = 0%E.
  apply: (@menne_local_limit_stationary R (n + m) n B1 (fun i => V_ (nu i)) W
    (fun i => e_ (nu i) * K0 M) (fun i => is_V (nu i)) is_W converges_V).
    rewrite -(mul0r (K0 M)); apply: cvgM; [exact: converges_e | exact: cvg_cst].
  by move=> i; have [_ variation_bound _ _ _] := normalised (nu i).
have flat : W [set w | (set_val w).2 <> T0] = 0%E.
  apply: (@menne_local_flat_planes R (n + m) n B1 W T0
    (fun i => (e_ (nu i) + mdist T0 (T_ (nu i))) * (M * omega)) (fun i => V_ (nu i))
    open_B1 is_W converges_V).
    have distance0 := menne_grassmann_distance_cvg converges_T.
    have sum_zero : (fun i => (e_ (nu i) + mdist T0 (T_ (nu i)) : R^o)) @ \oo --> 0.
      rewrite -[0 : R^o](addr0 0); apply: cvgD; [exact: converges_e | exact: distance0].
    rewrite -(mul0r (M * omega)); apply: cvgM; [exact: sum_zero | exact: cvg_cst].
  move=> i f test_f.
  have [_ _ mass tilt_bound _] := normalised (nu i).
  apply: le_trans (menne_moving_tilt_bound T0 (is_V (nu i)) mass tilt_bound test_f) _.
  by rewrite mulrDl.
have [_ _ layers] := @menne_3_1 R n m T0 0 1 W integral_W stationary flat.
have origin_in : mdist (0 : X) 0 < 1 by rewrite mdistxx ltr01.
have [q [support_q _ mass_q]] := layers 0 origin_in.
pose cone T z t := set_val @^-1` (pi @^-1` menne_cone_part T s (0 : X) z t) : set (L B1).
have cone_W : (W (cone T0 z0 t0) <= ((1 - delta) * omega * t0 ^+ n)%:E)%E.
  apply: (@menne_moving_open_mass_bound R (L B1) (fun i => V_ (nu i)) W
    (fun i => cone (T_ (nu i)) (z_ (nu i)) (t_ (nu i))) (cone T0 z0 t0)
    (fun i => (1 - delta) * omega * t_ (nu i) ^+ n) ((1 - delta) * omega * t0 ^+ n)
    locally_compact (fun i => is_V (nu i)) measure_W radon_W converges_V).
  - apply: cvgM; first exact: cvg_cst.
    exact: menne_power_cvg converges_t'.
  - exact: (@menne_local_preimage_open B1 _
      (menne_cone_part_open (T:=T0) (s:=s) (z:=z0) (t:=t0))).
  - move=> i; exact: (@menne_local_preimage_open B1 _
      (menne_cone_part_open (T:=T_ (nu i)) (s:=s) (z:=z_ (nu i)) (t:=t_ (nu i)))).
  - move=> C compact_C C_cone.
    pose C' := (fun w : L B1 => (set_val w).1) @` C.
    have compact_C' : compact C'.
      exact: continuous_compact (continuous_subspaceT (@menne_local_point_continuous B1))
        compact_C.
    have bounded y : C' y -> N y <= 1.
      move=> [w _ <-]; have inside : B1 (set_val w).1 := set_valP w.
      move: inside; rewrite /metric_open_ball /= inner_metric_distanceE sub0r inner_normN.
      exact: ltW.
    have inside : C' `<=` [set y | mdist z0 y < t0 /\
        s * N y < N ((set_val T0 : Hom E E) y)].
      by move=> _ [w Cw <-]; have := C_cone w Cw; rewrite /cone /menne_cone_part /= subr0.
    have := menne_moving_cone_containment converges_T converges_z' converges_t' compact_C'
      bounded inside.
    apply: filterS=> i containment w Cw.
    have [ball_i plane_i] := containment _ (imageP _ Cw).
    by rewrite /cone /menne_cone_part /= subr0; split.
  - apply: filterE=> i.
    have [_ _ _ _ [_ cone_lt _ _]] := normalised (nu i).
    exact: ltW cone_lt.
have balls_W rho : 0 < rho -> rho < 1 ->
    ((delta * omega * rho ^+ n)%:E <= weight B1 W (metric_closed_ball (0%R : X) rho))%E.
  move=> rho0 rho1.
  have ball_B1 : metric_closed_ball (0 : X) rho `<=` B1.
    by move=> y; rewrite /metric_closed_ball /metric_open_ball /= => /le_lt_trans; apply.
  change ((delta * omega * rho ^+ n)%:E <=
    W (set_val @^-1` (pi @^-1` metric_closed_ball (0%R : X) rho)))%E.
  apply: (@menne_compact_mass_lower_limit R (L B1) (fun i => V_ (nu i)) W
    (set_val @^-1` (pi @^-1` metric_closed_ball (0 : X) rho)) (delta * omega * rho ^+ n)
    locally_compact (fun i => is_V (nu i)) measure_W radon_W converges_V
    (menne_local_compact_preimage (@euclidean_closed_metric_ball_compact R (n + m) 0 rho)
      ball_B1)).
  apply: filterE=> i.
  have [_ _ _ _ [balls _ _ _]] := normalised (nu i).
  by apply: balls; rewrite rho0 rho1.
have fixed0 : (set_val T0 : Hom E E) z0 = z0.
  apply: (menne_limit_fixed_plane converges_T converges_z').
    move=> i; have [_ _ _ _ [_ _ [di0 ti0 _ sumi balli] _]] := normalised (nu i).
    move: balli; rewrite /metric_closed_ball /= inner_metric_distanceE sub0r inner_normN.
    move=> zi; lra.
  by move=> i; have [_ _ _ _ [_ _ _ fixedi]] := normalised (nu i).
have inside_unit : mdist (0 : X) z0 + t0 <= 1.
  by apply: le_trans sum0; rewrite lerD2r.
have measure_weight : is_measure (weight B1 W).
  exact: measure_pushforward_is_measure _ (measure_pushforward_is_measure _ measure_W).
have cone_set : [set x : X | mdist z0 x < t0 /\ s * N x < N ((set_val T0 : Hom E E) x)] =
    menne_cone_part T0 s 0 z0 t0.
  by apply/seteqP; split=> y; rewrite /menne_cone_part /= subr0.
apply: (@menne_central_plane_cone_contradiction R n (n + m) (weight B1 W) T0 z0 t0 s delta
  positive_n measure_weight fixed0 t00 inside_unit s1 delta0 balls_W).
  move=> support0; exists q; split; first exact/support_q.
  move=> A A_plane; apply: mass_q=> y /A_plane [plane_y unit_y].
  by split=> //; rewrite /= subr0.
by rewrite cone_set.
Qed.

End ContradictionArgument.

Section MainTheorem.
Variable R : realType.

(** Source for [menne_3_2_of_positive_dimensional_compactness]:
    Menne (2010), Lemma 3.2,
    pp. 379–380, proved by contradiction from the compactness theorem
    Allard 6.4 in the dimensions of 3.2 and from 3.1.
    For ε_j = 1/(j+1), a
    counterexample is normalised by [menne_3_2_normalisation], and
    [menne_3_2_contradiction] excludes the resulting sequence. Principal
    result. *)
Theorem menne_3_2_of_positive_dimensional_compactness :
  (forall N k : nat, (0 < k <= N)%N -> @allard_6_4_statement R N k) ->
  @menne_3_2_statement R.
Proof.
move=> compactness m n delta s M _ positive_n delta01 s01 M0.
apply: contrapT=> failure.
pose e_ (j : nat) : R := j.+1%:R^-1.
have e_bounds j : 0 < e_ j <= 1.
  by rewrite /e_ invr_gt0 ltr0n /= invf_le1 ?ltr0n // ler1n.
have e_zero : e_ @ \oo --> 0 := @cvg_harmonic R.
have counter j : exists x : projection_grassmann R (n + m) n * R * R *
    inner_metric_space (@euclidean_inner_productP R (n + m)) *
    (set (@metric_subset R (grassmann_bundle R (n + m) n)
      (@grassmann_bundle_point R (n + m) n @^-1`
        metric_open_ball (0 : inner_metric_space (@euclidean_inner_productP R (n + m))) 1))
      -> \bar R),
    menne_3_2_normalised delta s M (e_ j) x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2.
  apply: contrapT=> none; apply: failure; exists (e_ j).
  have [e0 _] := andP (e_bounds j).
  split=> // a r T d t zeta V W mu variation tilt r0 d0 t0 max_dr zeta_d fixed_zeta sum_dt
    integral_V _ variation_V mass_V tilt_V balls_V.
  rewrite leNgt; apply/negP=> cone_lt; apply: none.
  have [d' [t' [zeta' [V' normal]]]] := @menne_3_2_normalisation R n m delta s M (e_ j) a r
    T d t zeta V positive_n M0 e0 r0 d0 t0 max_dr zeta_d fixed_zeta sum_dt integral_V
    variation_V mass_V tilt_V balls_V cone_lt.
  by exists (T, d', t', zeta', V').
have [D normalised] := choice counter.
have dim : (0 < n <= n + m)%N by rewrite positive_n leq_addr.
exact: (@menne_3_2_contradiction R n m delta s M positive_n delta01 s01 M0 (compactness _ _ dim)
  (fun j => (D j).1.1.1.1) (fun j => (D j).1.1.1.2) (fun j => (D j).1.1.2)
  (fun j => (D j).1.2) (fun j => (D j).2) e_ e_bounds e_zero normalised).
Qed.

(** The original adapter accepts a compactness assertion in every
    natural dimension. Its proof only uses the dimensions of 3.2. *)
Theorem menne_3_2_of_compactness :
  (forall N k : nat, @allard_6_4_statement R N k) -> @menne_3_2_statement R.
Proof.
move=> compactness; apply: menne_3_2_of_positive_dimensional_compactness.
by move=> N k _; exact: compactness.
Qed.

End MainTheorem.
