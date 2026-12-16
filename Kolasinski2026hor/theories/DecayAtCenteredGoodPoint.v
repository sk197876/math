(** Kolasiński, Theorem 9.25 at a centred point of the set in 9.6.
    Make the choices in 9.2, construct the canonical approximation
    in the prescribed open ball, and use the same height on the
    original local varifold. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm HilbertFormCompactness
  OrthogonalMaps EuclideanRectangularAdjoint MetricClosedBalls MetricSubsetBackground CoveringFamilyUP EuclideanBallVolume
  MeasureUP MeasureBasic MeasureSupport MetricDensities PositiveRadiusLimits PartialFunctionUP MeasureApproximateTangentUP
  RealPower NormRegularity FiniteInnerSmoothSubmanifoldUP LipschitzUP LipschitzBasic
  EuclideanHomInnerCharts EuclideanHomOperator SymmetricForms ContinuousMultilinearSealed RegularityStatement CurrentMapDifferential.
From Federer Require Import EuclideanLebesgueDimensions MeasureRestriction TotalScalarLpFiniteSeminorm.
From GT2001 Require Import PotentialMorreyMollification.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardLocalVarifoldOpenRestriction AllardCompactnessStatement.
From Menne2010 Require Import ApproximationStatement MultilayerStatements.
From Menne2012 Require Import Lemma57Statement Lemma57HeightCoverNorm.
From MK2 Require Import HeightCylinderGeometry Section8LemmaSetting Section8Lemma Section8TiltMeasures
  DecayExcess DecayGoodPointScale DecayRestrictedPointBounds DecayStationaryApproximation DecayOpenRestriction
  DecaySetupScalars DecaySetupTolerances DecayInterpolationMenne DecayContractionParameters DecaySupremum
  DecayApproximationSetup DecayInComparisonSetup DecayComparisonCutoff DecayBetaRestriction
  HomogeneousEstimate DecayCommonComparisonFamily DecayMeanComparisonStationaryFamily DecayHeightLocalComparison
  DecayComparisonExcessFamily DecayComparisonGeometryData.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayAtCenteredGoodPoint.
Variables (R : realType) (k l Q : nat).
Local Notation m := (k.+1).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation H := (Hom (E m) (E l)).
Local Notation Hessian := (S_m H R^o 2).
Local Notation domain t := ([set x : X m | N m (x-0) < t]).
Local Notation derivative t v := (@current_map_differential R m l (domain (32*t)) (v (32*t))).
Local Notation second_jet_norm t v y :=
  (@ContinuousMultilinear.norm R 2%N (E m) (E l) (N m) (N l) (GN m) (GN l)
    (@regularity_jet R m (E l) _ (IP l) (domain (32*t)) (v (32*t)) 2%N y)).
Local Notation Bm t := (@metric_closed_ball R (X m) (0%R:X m) t).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation Loc U := (@metric_subset R GB (pi @^-1` U)).
Local Notation B t := (@metric_closed_ball R (X n) (0%R:X n) t).
Local Notation O t := (@metric_open_ball R (X n) (0%R:X n) t).
Variables (U : set (X n)) (V : set (Loc U) -> \bar R) (T : GA).
Variables (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation mu := (local_varifold_weight V).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation cp := (@mk2_9_2_pinning_constant R m).
Local Notation mR := (m%:R:R).
Local Notation delta := (((2:R)^+4)^-1).
Local Notation eighth := (((2:R)^+8)^-1).
Local Notation Mmass := (2*Q%:R*(4:R)^+m).
Local Notation cyl s := (@mk2_closed_cylinder R n m T (0:X n) s s).
Local Notation tilt A := (mk2_squared_tilt T (allard_local_to_ambient V) A).
Local Notation Theta := ([set x : X n | partial_function_graph (metric_density m mu) x (Q%:R:R)%:E]).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation graph f := ((fun x : X m => (j x+i (f x) : X n)) @` setT).
Local Notation beta W V s M := (@mk2_9_8_beta R m l W T (0%R:X n) s V M).
Local Notation zeta beta := (@mk2_9_25_decay_supremum R beta).
Local Notation Delta G0 G G8 := (@mk2_9_2_comparison_derivative_constant R m G0 (G 2%N) G8).
Local Notation Delta2 Nb := (@mk2_9_2_bad_set_measure_constant R m (menne2012_gamma7 R m Q) Nb%:R).
Local Notation Delta3 := (@mk2_9_2_small_scale_tilt_constant R m).
Local Notation CHT := (@mk2_9_2_height_tilt_constant R n m).
Local Notation cpsi G0 G G8 := (@mk2_9_2_height_constant R m Q (Delta G0 G G8)).
Local Notation C4 := (@menne2012_5_7_8_height_constant R m*Q%:R).
Local Notation C5 := (4*Q%:R*(@mk2_9_22_interpolation_constant R m)).
Local Notation C1 G := (3*(((2:R)^+9)^+m*Num.max 1 (menne2012_gamma7 R m Q)*G)).
Local Notation C2 G := ((2:R)^+(9 * m + 3)%N*mR*Q%:R+8*mR*C1 G).
Local Notation C3 G C := (C2 G*C+7*mR*C1 G).
Local Notation C6 C K := (64*K C*Num.max 1 (17*C)).
Local Notation Cheight G C K :=
  (C4*(C5+1)*Num.max (Num.sqrt (C1 G)+1+3*Num.sqrt (C2 G)) (2*C6 C K*(C3 G C+C2 G))).

Theorem mk2_9_25_decay_at_centered_good_point (contraction D coefficient_tolerance : R) :
  0 < coefficient_tolerance -> (2 <= m)%N -> (0 < l)%N -> (0 < Q)%N -> 0 < contraction < 1 -> 0 < D -> B D `<=` U ->
  open U -> is_local_integral_varifold V -> @allard_local_total_first_variation R n m U V U = 0%E ->
  mk2_8_2_projections T p q -> Theta 0 ->
  (forall v, measure_approximate_tangent_cone (inner_norm_real_norm (IP n)) mu m (0:X n) v ->
    (set_val T : Hom (E n) (E n)) v = v) ->
  positive_radius_upper_limit (fun s => (tilt (B s)/(s^+m)%:E)%E) = 0%E ->
  (forall e, 0 < e -> exists d, 0 < d /\ forall s, 0 < s < d -> (mu (B s `\` Theta) <= (e*s^+m)%:E)%E) ->
  exists (r : R) (f : R -> X m -> X l),
    let b s := fine (beta U V s (graph (f s))) in
    0 < r <= 1 /\
    (forall s, 0 < s < r -> norm_class_all_orders (GN m) (GN l) setT (f s) /\
      @is_euclidean_smooth_submanifold R n m (graph (f s)) /\ beta U V s (graph (f s)) \is a fin_num) /\
    (exists b0, forall s, 0 < s < r -> zeta b s <= b0) /\
    (forall s, 0 < (2:R)^+20*s < r -> zeta b s <= contraction*zeta b ((2:R)^+20*s)) /\
    exists (r0 kappa C G0 Lambda : R) (Gamma : nat -> R) (K : R -> R)
      (dPhi dG : H -> Hom H R^o) (Hess : H -> Hessian) (g : X m -> X l)
      (v : R -> X m -> X l) (F : R -> X m -> H) (P : R -> X m -> GA) (chi : X m -> R^o) (E0 : R),
      let W := @allard_local_open_restrict R n m U (O (4*r0)) V in
      let xi := @mk2_9_11_comparison_tilt_supremum R m l (O (4*r0)) W T p P in
      r = Num.min 1 (r0/(2:R)^+20) /\ 0 < r0 /\ 0 < Lambda /\ 0 < C /\
      C*mR*Lambda <= coefficient_tolerance /\
      @mk2_9_23_common_area_comparison_data R k l kappa C G0 Gamma K dPhi dG Hess /\
      @mk2_9_23_comparison_integrand_differentials R k l dG Hess /\
      (forall s, f s = @mk2_9_11_comparison_cutoff R m l s chi (v (32*s))) /\
      (forall t, 0 < t -> @mk2_9_23_comparison_solution_data R k l G0 Gamma dPhi dG t
        (domain t) (@gt_ball_norm_domain_interior R m 0 t) g (v t) (F t)) /\
      (forall t, 0 < t < r -> forall x y, Bm (4*t) x -> Bm (2*t) y ->
        @euclidean_operator_norm R m l (derivative t v x)+(32*t)*second_jet_norm t v y <= Lambda) /\
      (exists M, 0 <= M /\ forall t, 0 < t < r ->
        (forall x, Bm (4*t) x -> N l (v (32*t) x) <= cp*Lambda*t) /\
        finite_total_scalar_lp_norm
          (measure_restrict (@euclidean_lebesgue_measure R m) (domain (32*t))) (2:R)%:E
          (fun x => inner_norm (@euclidean_hom_inner_productP R m l) (F (32*t) x)) <=
          M*real_power (256*t) (mR/2)) /\
      0 <= E0 /\ (forall s, 0 < (2:R)^+10*s < r ->
        let t := (2:R)^+10*s in
        let E := @mk2_9_24_larger_comparison_gradient_norm R k l s (v (4096*s)) (F (4096*s)) in
        0 <= xi t <= CHT*zeta b t /\ 0 <= E /\ E^+2 <= E0*s^+m*(xi t)^+2) /\
      forall s, 0 < s < r ->
        @mk2_9_13_comparison_geometry R m l T p s (v (32*s)) (f s) (graph (f s)) /\
        b s <= zeta b s.
Proof.
move=> coefficient_tolerance0 dim codim Q0 contraction_range D0 D_U open_U integral_V stationary_V frame density tangent tilt_limit density_error.
have m0 : (0 < m)%N := ltn0Sn k.
have [kappa [C [G0 [cstar [G [K [chi [dPhi [dG [Hess [kappa_range [C0 [G00 [G0pos [K0 [cp_star [integrand_bounds [integrand build]]]]]]]]]]]]]]]]]] :=
  @mk2_9_25_decay_in_comparison_setup R k l Q contraction contraction_range.
have Qpos : (0:R) < Q%:R by rewrite ltr0n.
have omega0 := (@euclidean_unit_ball_volumeE R m).2.
have delta_value : delta = (1/16:R) by rewrite div1r -natrX.
have delta0 : 0 < delta by rewrite delta_value divr_gt0 ?ltr0n.
have delta_range : 0 < delta < 1/2 by rewrite delta0 delta_value; lra.
have delta_range1 : 0 < delta <= 1.
  by rewrite delta0 delta_value ler_pdivrMr ?ltr0n // mul1r ler1n.
have M1 : 1 <= Mmass.
  have R4 : (1:R) <= (4:R)^+m by rewrite -natrX ler1n expn_gt0.
  have Q1 : (1:R) <= Q%:R by rewrite ler1n.
  have m1 : (1:R) <= 2*Q%:R by apply: le_trans _ (ler_wpM2l (ler0n R 2) Q1); rewrite mulr1 ler1n.
  by have bound := ler_pM (@ler01 R) (@ler01 R) m1 R4; rewrite mul1r in bound.
have quarter0 : (0:R) < 1/4 by rewrite divr_gt0 ?ltr0n.
have quarter_small : (1/4:R) < 4 by rewrite ltr_pdivrMr ?ltr0n // -natrM ltr1n.
have [small_hessian [small_hessian0 _]] :=
  @mk2_6_31_from_homogeneous_data R m l (1/4) 4 m0 quarter0 quarter_small.
pose threshold := Num.min small_hessian coefficient_tolerance.
have threshold0 : 0 < threshold by rewrite /threshold lt_min small_hessian0 coefficient_tolerance0.
have threshold_cap : threshold <= coefficient_tolerance by rewrite /threshold ge_min lexx orbT.
have Cm0 : 0 <= C*mR := mulr_ge0 (ltW C0) (ler0n R m).
have [eta_schauder [eta_schauder0 [_ schauder_small]]] :=
  @mk2_6_31_order_independent_threshold R (C*mR) threshold Cm0 threshold0.
have [Lambda [slope_range slope_root slope_Q slope_schauder [slope_delta slope_cut]]] :=
  @mk2_9_2_cutoff_slope_tolerance R m Q cstar kappa eta_schauder m0 Q0 cp_star kappa_range eta_schauder0.
have coefficient_small := le_trans (schauder_small Lambda slope_schauder).1 threshold_cap.
have [Lambda0 Lambda_k] := andP slope_range.
have slope_half : Lambda <= 1/2 by apply: le_trans slope_delta _; rewrite -natrX; lra.
have [eta8 [eta [eta80 [eta0 data]]]] := build Mmass Lambda delta codim Q0 M1 Lambda0 delta_range1.
have [Nb [G8 [etaM [etaA [Nb0 [etaA_range approx]]]]]] :=
  @mk2_9_10_stationary_approximation R m l Q Lambda delta dim codim Q0 Lambda0 delta_range slope_delta.
have [G11 bad_geom] := @mk2_8_2_u_of R m l.
pose gamma := Num.min eighth (Num.min (eighth*omega) (Num.min eta etaA)).
have eighth0 : 0 < eighth by rewrite invr_gt0 exprn_gt0 ?ltr0n.
have gamma0 : 0 < gamma by rewrite /gamma !lt_min eighth0 mulr_gt0 ?omega0 ?eta0 ?(andP etaA_range).1.
have gammaA : gamma <= etaA by rewrite /gamma !ge_min lexx !orbT.
have gamma_eta : gamma <= eta by rewrite /gamma !ge_min lexx !orTb !orbT.
have gamma_range : 0 < gamma <= 1 by rewrite gamma0 (le_trans gammaA (andP etaA_range).2).
pose H8 := Num.max 1 (G8 gamma).
pose H11 := Num.max 1 (G11 gamma).
have H80 : 0 < H8 by rewrite /H8 lt_max ltr01.
have H110 : 0 <= H11 by rewrite /H11 le_max ler01.
have D10 : 0 < Delta G0 G H8.
  rewrite /mk2_9_2_comparison_derivative_constant.
  by rewrite !mulr_gt0 ?real_power_strictly_positive ?ltr0n ?addr_gt0 ?G00 ?G0pos ?H80.
have D20 : 0 < Delta2 Nb.
  have g70 : 0 < menne2012_gamma7 R m Q.
    rewrite /menne2012_gamma7.
    have first : 0 < 3+2*(Q%:R:R) by rewrite addr_gt0 ?ltr0n ?mulr_gt0.
    have second : 0 <= (12*(Q%:R:R)+6)*5^+m by rewrite mulr_ge0 ?addr_ge0 ?mulr_ge0 ?exprn_ge0 ?ler0n.
    apply: lt_le_trans first _.
    by rewrite lerDl.
  by rewrite /mk2_9_2_bad_set_measure_constant !mulr_gt0 ?ltr0n ?g70.
pose e0 := @mk2_9_2_maximum_error R m gamma Lambda (Delta G0 G H8) (Delta2 Nb) Delta3.
pose lambda0 := @mk2_9_2_height_mass_tolerance R m eta8.
have [e0pos e0cap lambda0pos limit_half limit_eta] :=
  @mk2_9_2_positive_tilt_and_height_tolerances R m Q Lambda gamma G0 (G 2%N) H8 eta8 Nb
    m0 Nb0 Lambda0 gamma_range G00 (G0pos 2%N) H80 eta80.
have P0 : 0 < cpsi G0 G H8.
  rewrite /mk2_9_2_height_constant; apply: addr_gt0 ltr01 _.
  have root0 : 0 < Num.sqrt (2*Q%:R*omega).
    rewrite sqrtr_gt0.
    exact: (mulr_gt0 (mulr_gt0 (ltr0n R 2) Qpos) omega0).
  exact: (mulr_gt0 (mulr_gt0 (exprn_gt0 m (ltr0n R 2)) root0) D10).
have CHT0 : 0 < CHT.
  rewrite /mk2_9_2_height_tilt_constant; apply: mulr_gt0; first exact: real_power_strictly_positive _ (ltr0n R 2).
  apply: addr_gt0 _ ltr01.
  by rewrite mulr_gt0 ?sqrtr_gt0 ?addr_gt0 ?ltr0n ?ler0n.
have Cheight0 : 0 < Cheight H11 C K.
  have height0 := @menne2012_5_7_8_height_constant_positive R m.
  have interpolation0 := @mk2_9_22_interpolation_constant_nonnegative R m.
  apply: mulr_gt0 (mulr_gt0 (mulr_gt0 height0 Qpos) _) _.
  - have h : 0 <= C5 by rewrite !mulr_ge0 ?ler0n ?interpolation0.
    exact: (lt_le_trans ltr01 (ltac:(by rewrite -{1}(add0r (1:R)) lerD2r) : (1:R) <= C5+1)).
  rewrite lt_max; apply/orP; left.
  have h : 0 <= Num.sqrt (C1 H11)+3*Num.sqrt (C2 H11) by rewrite addr_ge0 ?mulr_ge0 ?sqrtr_ge0 ?ler0n.
  apply: lt_le_trans ltr01 _.
  by rewrite [Num.sqrt _+1]addrC -addrA lerDl.
have [lambda [eps [lambda_range [eps_range [small_eps [contraction1 contraction2]]]]]] :=
  @mk2_9_25_contraction_parameters R m (Cheight H11 C K) CHT (cpsi G0 G H8) contraction lambda0 e0
    m0 Cheight0 CHT0 P0 contraction_range lambda0pos e0pos.
have eps0 := (andP eps_range).1.
have eps_upper := (andP eps_range).2.
have eps_half : 0 < eps < 1/2 by rewrite eps0 (le_lt_trans eps_upper e0cap).
have [count_eps tilt_eps small_delta] := @mk2_9_10_setup_error_bounds R m Lambda gamma (Delta G0 G H8) (Delta2 Nb) eps
  m0 gamma_range D10 D20 eps0 eps_upper.
have [_ slope_eps slope_gamma tilt_gamma] := @mk2_9_2_maximum_error_bounds R m gamma Lambda (Delta G0 G H8) (Delta2 Nb) Delta3 eps
  m0 D10 D20 eps_upper.
have [r0 [r00 [B_U [mass_B [cone [mass_C [exc_C [outer_tilt inner_tilt]]]]]]]] :=
  @mk2_9_6_centered_setup_scale R m l Q U V T p q eps D m0 eps_half D0 D_U open_U integral_V stationary_V frame
    density tangent tilt_limit density_error.
pose W := @allard_local_open_restrict R n m U (O (4*r0)) V.
have [integral_W [stationary_W [_ [weight_agrees _]]]] :=
  @mk2_9_10_open_restriction R n m U V r0 B_U integral_V stationary_V.
have open_W := @metric_open_ball_open R (X n) 0 (4*r0).
have O_U : O (4*r0) `<=` U by move=> z near; exact: B_U z (ltW near).
have cone_eps z : B (4*r0) z -> measure_support mu z -> N l (q z) <= eps*N n z/4.
  move=> near supported; apply: le_trans (cone z near supported) _.
  have min_le : Num.min eps (1-2*(1/16)) <= eps by rewrite ge_min lexx.
  have move_divisor : eps*N n z/4 = (eps/4)*N n z by ring.
  rewrite move_divisor.
  have fourth0 : 0 <= ((4:R)^-1) by rewrite invr_ge0 ler0n.
  have div_le := @ler_wpM2r R ((4:R)^-1) fourth0 _ _ min_le.
  exact (@ler_wpM2r R (N n z) (inner_norm_nonnegative (IP n) z) _ _ div_le).
have [W_finite W_height W_tilt W_exc [W_mass good]] :=
  @mk2_9_7_restricted_point_bounds R m l Q U V T p q r0 eps m0 Q0 r00 eps_half B_U integral_V stationary_V frame
    cone_eps mass_B exc_C outer_tilt inner_tilt.
have gammaA_range : 0 < gamma <= etaA by rewrite gamma0 gammaA.
have mass_C_delta :
    (mu (menne_cylinder T (0%R:X n) r0 r0%:E) <= ((Q%:R+1-delta)*omega*r0^+m)%:E)%E.
  rewrite delta_value.
  exact: (mass_C r0 (andb_true_intro (conj r00 (lexx _)))).
have cone_delta z : B (4*r0) z -> measure_support mu z ->
    N l (q z) <= (Num.min eps (1-2*delta)/4)*N n z.
  by rewrite delta_value; exact: cone z.
have [data_W [centred_W [height_W results]]] := approx gamma r0 eps T p q U V gammaA_range r00 eps0 small_delta
  count_eps tilt_eps frame B_U integral_V stationary_V density mass_B mass_C_delta cone_delta outer_tilt inner_tilt.
have [f [g [canon [fits [bary [origin [values [g0 [lip_f [lip_g [_ [_ [meas_X [holes [hole_rel [gradient hole_abs]]]]]]]]]]]]]]]] := results.
have Gamma8 := gradient g bary.
have Gamma11 := bad_geom Q Mmass delta gamma r0 r0%:E T p q (O (4*r0)) W data_W gamma_range centred_W.
have H8_value : H8=G8 gamma := max_idPr Gamma8.1.
have H11_value : H11=G11 gamma := max_idPr Gamma11.1.
have lipschitz x y : N l (g x-g y) <= Lambda*N m (x-y).
  have root1 : (1:R) <= Num.sqrt (Q%:R:R) by rewrite -[leLHS]sqrtr1 ler_sqrt ?ler01 ?ler1n.
  have root0 := lt_le_trans ltr01 root1.
  have inv_le : (Num.sqrt (Q%:R:R))^-1 <= 1.
    by rewrite -[leLHS]div1r ler_pdivrMr // mul1r.
  have compare : (Num.sqrt (Q%:R:R))^-1*Lambda <= Lambda.
    rewrite mulrC -{2}(mulr1 Lambda).
    exact (@ler_wpM2l R Lambda (ltW Lambda0) _ _ inv_le).
  have measured := lip_g.2 x y Logic.I Logic.I.
  rewrite !inner_metric_distanceE in measured.
  exact (le_trans measured (@ler_wpM2r R (N m (x-y)) (inner_norm_nonnegative (IP m) _) _ _ compare)).
have margin r : 0 < r -> (2:R)^+8*r < r0 -> (local_varifold_weight W (cyl r) <= (2*Q%:R*omega*(4*r)^+m)%:E)%E.
  move=> r_pos near.
  have scale : (4:R) <= (2:R)^+8 by rewrite -natrX ler_nat.
  have pass := @ler_wpM2r R r (ltW r_pos) _ _ scale.
  have margin_r : r < r0/4.
    rewrite ltr_pdivlMr ?ltr0n // [r*4]mulrC.
    exact (le_lt_trans pass near).
  exact (W_mass r (andb_true_intro (conj r_pos margin_r))).
have eps_le_delta : eps <= delta.
  have cap := @ler_wpM2l R delta (ltW delta0) _ _ (andP gamma_range).2.
  rewrite mulr1 in cap.
  exact (le_trans tilt_gamma cap).
have eps_nonneg : 0 <= eps <= 1/8.
  have cap : delta <= 1/8.
    rewrite delta_value ler_pdivlMr ?ltr0n // div1r mulrC.
    by rewrite ler_pdivrMr ?ltr0n // mul1r ler_nat.
  by rewrite (ltW eps0) (le_trans eps_le_delta cap).
have eps_gamma : eps <= gamma.
  apply: le_trans tilt_gamma _.
  have less : delta <= 1 := (andP delta_range1).2.
  rewrite -{2}(mul1r gamma).
  exact (@ler_wpM2r R gamma (ltW gamma0) _ _ less).
have eps_delta : eps <= 2*delta.
  apply: le_trans eps_le_delta _.
  rewrite -{1}(mul1r delta).
  exact (@ler_wpM2r R delta (ltW delta0) _ _ (ler1n R 2)).
subst f.
have slope_weak : 0 <= Lambda <= kappa by rewrite (ltW Lambda0) Lambda_k.
have cutoff_small : cstar*Lambda <= 1/16 by rewrite -delta_value.
have gamma_weak : 0 <= gamma <= 1 by rewrite (ltW gamma0) (andP gamma_range).2.
have [r [v [F [P answer]]]] := data (O (4*r0)) W T p q g r0 gamma eps H8 H11 lambda lambda0 Nb
  r00 dim frame eps0 slope_weak cutoff_small gamma_weak
  g0 lipschitz open_W integral_W stationary_W (@subset_refl _ _) W_finite W_tilt
  origin values fits bary meas_X lip_f H110 slope_half slope_Q holes (ltac:(by rewrite H8_value; exact Gamma8))
  data_W hole_rel (ltac:(by rewrite H11_value; exact Gamma11)) slope_root eps_nonneg eps_gamma eps_delta
  W_height good hole_abs W_exc slope_eps slope_gamma small_eps (andP lambda_range).2 limit_half limit_eta
  (ltac:(by rewrite gamma0 gamma_eta)) contraction1 contraction2 margin.
pose graphs s := graph (@mk2_9_11_comparison_cutoff R m l s chi (v (32*s))).
pose fgraph s := @mk2_9_11_comparison_cutoff R m l s chi (v (32*s)).
have [r_value [r_range [smooth [bounded [decays [dirichlet [mixed_derivatives [pins [gradient_energy graph_data]]]]]]]]] := answer.
have actual s : 0 < s < r -> beta (O (4*r0)) W s (graphs s) = beta U V s (graphs s).
  move=> /andP[s0 sr].
  have s_r0 : s < r0.
    move: sr; rewrite r_value lt_min=> /andP[_ bound].
    have le0 : r0/(2:R)^+20 <= r0.
      rewrite ler_pdivrMr ?exprn_gt0 ?ltr0n // -{1}(mulr1 r0) ler_pM2l //.
      by rewrite -natrX ler1n expn_gt0.
    exact: lt_le_trans bound le0.
  apply: (@mk2_9_25_beta_open_restriction R m l U (O (4*r0)) V T 0 s (graphs s) integral_V.1 open_W O_U)=> z at_z.
  have bound : mdist (0%R:X n) z <= 2*s := @mk2_9_7_closed_cylinder_enclosing_ball R m l T s z at_z.
  have smaller : 2*s < 2*r0 by rewrite ltr_pM2l ?ltr0n.
  have two_four : (2:R) <= 4 by rewrite ler_nat.
  have outer := @ler_wpM2r R r0 (ltW r00) _ _ two_four.
  exact (le_lt_trans bound (lt_le_trans smaller outer)).
have zeta_agree s : 0 < s < r ->
    zeta (fun t => fine (beta (O (4*r0)) W t (graphs t))) s = zeta (fun t => fine (beta U V t (graphs t))) s.
  move=> /andP[_ sr]; rewrite /mk2_9_25_decay_supremum; congr (sup _).
  have in_range t : 0 < t <= s -> 0 < t < r.
    by move=> /andP[t0 ts]; rewrite t0 (le_lt_trans ts sr).
  apply/seteqP; split.
  - move=> x [t interval <-].
    have ht : 0 < t <= s := interval.
    exists t; first exact interval.
    exact (congr1 fine (esym (actual t (in_range t ht)))).
  move=> x [t interval <-].
  have ht : 0 < t <= s := interval.
  exists t; first exact interval.
  exact (congr1 fine (actual t (in_range t ht))).
exists r,fgraph; split; first exact r_range.
split.
- move=> s near; have [sm [sm_graph finite]] := smooth s near.
  split; first exact sm.
  split; first exact sm_graph.
  exact (eq_ind _ (fun b : \bar R => b \is a fin_num) finite _ (actual s near)).
split.
- have [b0 stays] := bounded; exists b0=> s near.
  change (zeta (fun t => fine (beta U V t (graphs t))) s <= b0).
  rewrite -(zeta_agree s near).
  exact: stays s near.
split.
- move=> s /[dup] near /andP[large0 larger].
  have p0 : 0 < (2:R)^+20 by rewrite exprn_gt0 ?ltr0n.
  have s0 : 0 < s by move: large0; rewrite pmulr_rgt0 ?p0.
  have less_s : s <= (2:R)^+20*s.
    have pow1 : (1:R) <= (2:R)^+20 by rewrite -natrX ler1n expn_gt0.
    by have scaled := @ler_wpM2r R s (ltW s0) _ _ pow1; rewrite mul1r in scaled.
  have small_s : 0 < s < r by rewrite s0 (le_lt_trans less_s larger).
  change (zeta (fun t => fine (beta U V t (graphs t))) s <=
    contraction * zeta (fun t => fine (beta U V t (graphs t))) ((2:R)^+20*s)).
  rewrite -(zeta_agree s small_s) -(zeta_agree _ near).
  exact: decays s near.
exists r0,kappa,C,G0,Lambda,G,K,dPhi,dG,Hess,g,v,F,P,chi,(C2 H11).
split; first exact r_value.
split; first exact r00.
split; first exact Lambda0.
split; first exact C0.
split; first exact coefficient_small.
split; first exact integrand_bounds.
split; first exact integrand.
split; first by [].
split; first exact dirichlet.
split; first exact mixed_derivatives.
split.
- exists (H8*eps); split; first exact: mulr_ge0 (ltW H80) (ltW eps0).
  move=> t near; have [pin norm] := pins t near.
  split; first exact pin.
  by rewrite mulrAC; exact norm.
split.
- have nonnegative : 0 <= C1 H11 by rewrite !mulr_ge0 ?exprn_ge0 ?ler0n ?le_max ?ler01.
  exact: (addr_ge0
    (mulr_ge0 (mulr_ge0 (exprn_ge0 _ (ler0n R 2)) (ler0n R m)) (ler0n R Q))
    (mulr_ge0 (mulr_ge0 (ler0n R 8) (ler0n R m)) nonnegative)).
split.
- move=> s near t.
  pose xi := @mk2_9_11_comparison_tilt_supremum R m l (O (4*r0)) W T p P.
  pose E := @mk2_9_24_larger_comparison_gradient_norm R k l s (v (4096*s)) (F (4096*s)).
  change (0 <= xi t <= CHT*zeta (fun u => fine (beta U V u (graphs u))) t /\
    0 <= E /\ E^+2 <= C2 H11*s^+m*(xi t)^+2).
  rewrite -(zeta_agree t near).
  exact: gradient_energy s near.
move=> s near.
have [geometry cap] := graph_data s near.
split; first exact geometry.
change (fine (beta U V s (graphs s)) <= zeta (fun t => fine (beta U V t (graphs t))) s).
by rewrite -(actual s near) -(zeta_agree s near).
Qed.

End DecayAtCenteredGoodPoint.
