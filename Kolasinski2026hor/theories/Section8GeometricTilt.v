(** MK2, Lemma 8.2(u)(b)(c), pp. 35 and 37–38. Every point of the bad set
    near the origin has a witnessing ball of radius at most 4s for the
    variation or for the tilt relative to the tangent planes
    Tan(Sigma, w(p(xi))) of the graph w = p^* + q^* o u, with gamma/2
    in place of gamma. The covering argument of 8.2(r), with 2s,
    Tan(Sigma, w(p(xi))) and gamma/2 in place of s, T and gamma, then
    bounds the weight of the bad set in C(T,0,s,s).

    The varifold is a local varifold on the open set U, and the
    hypotheses (xii)–(xiv) and the bad set (vii) are those of the proof of
    8.2(r) in [Section8LocalBadSetMass]: the centred mass ratio is used
    with any positive normalisation, and the Radon property of the first
    variation is used as its finiteness on compact subsets of U. The
    integrands of (b) and (c) are evaluated on the field
    [xi -> Tan(Sigma, w(p(xi)))_nat], which is meaningful where p(xi) lies
    in W. The proof replaces it by the continuous field
    [mk2_retracted_tangent_field] with c = 8s, which agrees with it where
    |p(xi)| <= 8s, in particular on the centred closed ball of radius 6s
    containing all witnessing balls, and computes the integrals for the
    restriction of the varifold over a centred closed ball of radius 7s.
    The variation alternative of the witnesses keeps the threshold gamma,
    which is the stronger condition given by (b). The constant is
    Gamma = 16 m beta(n) gamma^(-2), where beta(n) is the number of
    disjoint families in Federer 2.8.14. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations
  EuclideanInnerProduct InnerProductUP InnerMetric InnerNorm FiniteCoordinates
  HomInner MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact MeasureUP
  MeasureBasic MeasurePushforward MeasureDensity RadonMeasureUP RadonBorelRegularity
  MetricDensities RealPower RealPowerExponentOrder RealPowerNaturalHausdorff
  ExtendedPositivePower SummableRealFunctionUP MetricSubsetBackground
  NormDifferentialUP NormClassOneUP TangentConeUP.
From Allard Require Import AllardOrthogonalProjectors AllardGrassmann AllardVarifolds
  AllardFirstVariation AllardFirstVariationFunctional AllardLocalVarifolds
  AllardLocalFirstVariation.
From Menne2012 Require Import ApproximationBadSet.
From Kolasinski2017 Require Import GraphTangentCoordinates.
From MK2 Require Import BadSetGoodScales HeightCylinderGeometry Section8TiltMeasures
  Section8HoleRegions Section8GraphTangentAngle Section8FieldTiltMeasures
  Section8GraphTangentField Section8WitnessCoverMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Section8GeometricTilt.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation Z := (R_n R (n-m)).
Local Notation H := (Hom E E).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation hC := (@euclidean_inner_productP R (n-m)).
Local Notation bP := (@coordinate_basisP R n).
Local Notation Q := (hom_inner_productP P P bP).
Local Notation X := (inner_metric_space P).
Local Notation HY := (inner_metric_space Q).
Local Notation N := (inner_norm P).
Local Notation NY := (inner_norm hB).
Local Notation NZ := (inner_norm hC).
Local Notation Hilbert := (inner_norm Q).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation Ball := (@metric_closed_ball R X).
Local Notation o := (0%R : X).
Local Notation exponent := (1 - (m%:R : R)^-1).
Local Notation K := ((4 : R)^+m.+1).
Local Notation mass measure t := (fine (measure (Ball o t))).
Local Notation Tan S a := (norm_tangent_cone N S a).

Local Lemma interior_ball d t : d < t -> Ball o d `<=` interior (Ball o t).
Proof.
move=> dt x hx.
have radius_positive : 0 < t-d by rewrite subr_gt0.
apply: (metricType_numDomainType.nbhs_mdistP x _).2.
exists (t-d)=> // y hy.
have tri := metric_triangle o x y.
change (is_true (mdist o x <= d)) in hx.
change (is_true (mdist x y < t-d)) in hy.
change (mdist o y <= t); lra.
Qed.

Local Lemma ball_shift (z : X) a b c : Ball o a z -> a + b <= c -> Ball z b `<=` Ball o c.
Proof.
move=> hz habc y hy; have tri := metric_triangle o z y.
change (is_true (mdist o z <= a)) in hz.
change (is_true (mdist z y <= b)) in hy.
change (mdist o y <= c); lra.
Qed.

Local Lemma ball_monotone (z : X) a b : a <= b -> Ball z a `<=` Ball z b.
Proof.
move=> hab y hy; change (is_true (mdist z y <= a)) in hy.
change (mdist z y <= b); exact: le_trans hy hab.
Qed.

Local Lemma centred_open_ball a b (U : set X) :
  a < b -> metric_open_ball o b `<=` U -> Ball o a `<=` U.
Proof. by move=> hab include_U x hx; apply: include_U; exact: le_lt_trans hx hab. Qed.

Local Lemma centred_norm x d : Ball o d x -> N x <= d.
Proof. by move=> hx; rewrite -inner_normN -[- x]add0r; exact: hx. Qed.

(** Source for [mk2_section8_cut_agreement]: the restriction of the
    varifold over a centred closed ball, as in the proof of MK2,
    Lemma 8.2(r), p. 37, preserves the weight, the total first
    variation and the tilt measures of every plane field on subsets of
    a smaller centred ball. Supporting lemma. *)
Lemma mk2_section8_cut_agreement (U : set X)
    (V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R) (tau : X -> H)
    (t d : R) (A : set X) :
  @allard_local_varifold R n m U V -> Ball o t `<=` U -> d < t -> A `<=` Ball o d ->
  let M := @allard_local_to_ambient R n m U V in
  let V0 := @allard_local_base_cut R n m U V (Ball o t) in
  [/\ varifold_weight V0 A = varifold_weight M A,
      total_first_variation V0 A = @allard_local_total_first_variation R n m U V A,
      mk2_field_hilbert_tilt tau V0 A = mk2_field_hilbert_tilt tau M A &
      mk2_field_squared_tilt tau V0 A = mk2_field_squared_tilt tau M A].
Proof.
move=> is_V in_U dt sub_A M V0.
have compact_t := @euclidean_closed_metric_ball_compact R n o t.
have sub_interior := subset_trans sub_A (interior_ball dt).
have sub_p : (pi @^-1` A) `<=` pi @^-1` Ball o t.
  move=> z hz; change (Ball o t z.1).
  exact: (@interior_subset X (Ball o t) z.1 (sub_interior z.1 hz)).
split.
- exact: (@allard_local_base_cut_agreement R n m U V (Ball o t) _ sub_p).
- symmetry; exact: (@allard_local_total_first_variationE R n m U V is_V (Ball o t)
    A compact_t in_U sub_interior).
- exact: (@allard_local_base_cut_density_agreement R n m U V (Ball o t) _ _ is_V
    compact_t in_U sub_p).
- exact: (@allard_local_base_cut_density_agreement R n m U V (Ball o t) _ _ is_V
    compact_t in_U sub_p).
Qed.

(** Source for [mk2_section8_local_finite]: the weight and the tilt
    measures of a continuous plane field are finite on compact subsets
    of U, by the Radon property of the restricted varifold, Allard 3.1.
    Supporting lemma. *)
Lemma mk2_section8_local_finite (U : set X)
    (V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R) (tau : X -> H) (C : set X) :
  @allard_local_varifold R n m U V -> continuous (fun x : X => (tau x : HY)) ->
  compact C -> C `<=` U ->
  let M := @allard_local_to_ambient R n m U V in
  (varifold_weight M C < +oo /\ mk2_field_hilbert_tilt tau M C < +oo /\
    mk2_field_squared_tilt tau M C < +oo)%E.
Proof.
move=> is_V continuous_tau compact_C sub_C M.
have is_cut := allard_local_base_cut_varifold is_V compact_C sub_C.
have [_ radon_weight] := allard_3_1 is_cut.
have [[_ radon_tilt] [_ radon_squared]] := mk2_field_tilt_radon continuous_tau is_cut.
have inside : (pi @^-1` C) `<=` pi @^-1` C by [].
have weight_eq := @allard_local_base_cut_agreement R n m U V C _ inside.
have tilt_eq := @allard_local_base_cut_density_agreement R n m U V C _
  (real_total_integrand (mk2_field_hilbert_tilt_weight tau)) is_V compact_C sub_C inside.
have squared_eq := @allard_local_base_cut_density_agreement R n m U V C _
  (real_total_integrand (mk2_field_squared_tilt_weight tau)) is_V compact_C sub_C inside.
split.
  change (M (pi @^-1` C) < +oo)%E; rewrite /M -weight_eq.
  exact: (@radon_compact_finite R X _ radon_weight _ compact_C).
split.
- change (measure_with_density M (real_total_integrand (mk2_field_hilbert_tilt_weight tau))
    (pi @^-1` C) < +oo)%E.
  rewrite /M -tilt_eq.
  exact: (@radon_compact_finite R X _ radon_tilt _ compact_C).
- change (measure_with_density M (real_total_integrand (mk2_field_squared_tilt_weight tau))
    (pi @^-1` C) < +oo)%E.
  rewrite /M -squared_eq.
  exact: (@radon_compact_finite R X _ radon_squared _ compact_C).
Qed.

(** Source for [mk2_8_2_u_c_constant]: the arithmetic of the constant
    in the proof of MK2, Lemma 8.2(u)(c), p. 38: with 1 <= beta <= 2
    for beta = m/(m-1) and 0 < gamma <= 1, the bound of the covering
    argument with gamma/2 in place of gamma is dominated by
    Gamma = 16 m N gamma^(-2). Supporting lemma. *)
Lemma mk2_8_2_u_c_constant (families : nat) (gamma a b : R) :
  (2 <= m)%N -> (0 < families)%N -> 0 < gamma -> gamma <= 1 -> 0 <= a -> 0 <= b ->
  [/\ 1 <= 16 * m%:R * families%:R / gamma^+2, 0 < exponent^-1 &
    families%:R * (real_power gamma^-1 exponent^-1 * a + 2 * m%:R / (gamma / 2)^+2 * b)
      <= 16 * m%:R * families%:R / gamma^+2 * (a + b)].
Proof.
move=> dimension positive_families positive_gamma gamma_le1 a0 b0.
have m2 : (2 <= m%:R :> R) by rewrite ler_nat.
have mp : (0 < m%:R :> R) by apply: lt_le_trans m2; rewrite ltr0n.
have gamma2 : 0 < gamma^+2 by rewrite exprn_gt0.
have gamma2_le1 : gamma^+2 <= 1.
  by apply: exprn_ile1; [exact: ltW | exact: gamma_le1].
have m_families : 1 <= m%:R * families%:R :> R.
  by rewrite -natrM ler1n muln_gt0 positive_families (ltnW dimension).
have inverse_m : (0 < (m%:R : R)^-1) by rewrite invr_gt0.
have inverse_half : (m%:R : R)^-1 <= 1/2.
  by rewrite -[X in X <= _]mul1r ler_pdivrMr //; lra.
have pp : 0 < exponent by lra.
have beta_one : 1 <= exponent^-1 by rewrite invf_ge1 //; lra.
have beta_two : exponent^-1 <= 2.
  by rewrite -[X in X <= _]mul1r ler_pdivrMr //; lra.
have gamma_inv1 : 1 <= gamma^-1 by rewrite invf_ge1.
have gamma_square := real_power_exponent_order_above_one gamma_inv1 beta_two.
have inverse_gamma_pos : 0 < gamma^-1 by rewrite invr_gt0.
rewrite (@real_power_natural_exponent R gamma^-1 2 (ltW inverse_gamma_pos)) exprVn
  in gamma_square.
split.
- rewrite ler_pdivlMr // mul1r -mulrA.
  apply: le_trans gamma2_le1 (le_trans m_families _).
  by rewrite ler_peMl ?(le_trans ler01 m_families) // ler1n.
- exact: lt_le_trans ltr01 beta_one.
have first : real_power gamma^-1 exponent^-1 <= 16 * m%:R / gamma^+2.
  apply: le_trans gamma_square _.
  by rewrite -[X in X <= _]mul1r ler_pM2r ?invr_gt0 //; lra.
have second : 2 * m%:R / (gamma / 2)^+2 <= 16 * m%:R / gamma^+2.
  have equal : 2 * m%:R / (gamma / 2)^+2 = 8 * m%:R / gamma^+2.
    by rewrite expr_div_n invf_div; ring.
  by rewrite equal ler_pM2r ?invr_gt0 //; lra.
have families_positive : (0 < families%:R :> R) by rewrite ltr0n.
have regroup : 16 * m%:R * families%:R / gamma^+2 * (a + b) =
    families%:R * (16 * m%:R / gamma^+2 * a + 16 * m%:R / gamma^+2 * b) by ring.
rewrite regroup ler_pM2l //.
exact: lerD (ler_wpM2r a0 first) (ler_wpM2r b0 second).
Qed.

(** Source for [mk2_8_2_u_b]: MK2, Lemma 8.2(u)(b), pp. 35 and 38:
    B cap B(0,2s) is contained in the set of z in C(T,0,r,h) cap B(0,2s)
    with Theta^{*m}(||V||, z) > 0 such that for some rho in (0,4s] either
    ||delta V|| B(z,rho) > gamma ||V|| B(z,rho)^(1-1/m) or
    int_{B(z,rho) x G(n,m)} |S_nat - Tan(Sigma, w(p(xi)))_nat| dV(xi,S) >
    (gamma/2) ||V|| B(z,rho). Direct formalisation. *)
Theorem mk2_8_2_u_b (U : set X) (V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R)
    (T : projection_grassmann R n m) (cylinder : set X) (r s gamma normalization : R)
    (p : Hom E Y) (q : Hom E Z) (j : Hom Y E) (k : Hom Z E) (W : set Y) (u : Y -> Z) :
  (2 <= m)%N -> 0 < r -> 0 < s < r/2 -> 0 < gamma -> 0 < normalization ->
  open U -> metric_open_ball o (4*r) `<=` U -> @allard_local_varifold R n m U V ->
  mk2_adapted_projections (set_val T) p q j k ->
  (forall y, NY y <= 8 * s -> W y) -> norm_class_one NY NZ W u ->
  (forall x y, W x -> W y ->
    NZ (u x - u y) <= (Num.sqrt (8 * m%:R))^-1 * gamma * NY (x - y)) ->
  let M := @allard_local_to_ambient R n m U V in
  let mu := varifold_weight M in
  let variation := @allard_local_total_first_variation R n m U V in
  let tilt := mk2_hilbert_tilt T M in
  (forall C : set X, compact C -> C `<=` U -> (variation C < +oo)%E) ->
  (forall t, 0 < t < 4*r ->
    (1-1/2) * (normalization * t^+m) <= mass mu t /\
    mass mu t <= (1+1/2) * (normalization * t^+m)) ->
  (forall t, 0 < t < 4*r ->
    mass variation t < (gamma / K) * real_power (mass mu t) exponent) ->
  (forall t, 0 < t < 4*r -> mass tilt t < (gamma / K) * mass mu t) ->
  let w x := j x + k (u x) in
  let Sigma := w @` W in
  let tilt_Sigma := mk2_field_hilbert_tilt
    (fun xi : X => mk2_plane_projection m (Tan Sigma (w (p xi)))) M in
  menne_approximation_bad_set mu variation tilt m cylinder r gamma `&` Ball o (2*s) `<=`
  [set z | cylinder z /\ Ball o (2*s) z /\ (0 < upper_metric_density m mu z)%E /\
    exists rho, 0 < rho <= 4*s /\
      (menne_variation_bad_ball mu variation m gamma z rho \/
       gamma / 2 * fine (mu (Ball z rho)) < fine (tilt_Sigma (Ball z rho)))].
Proof.
move=> dimension positive_r /andP [positive_s s_small] positive_gamma positive_normalization
  open_U include_U is_V adapted ball_W class_u lipschitz_u M mu variation tilt
  finite_variation centered_mass centered_variation centered_tilt w Sigma tilt_Sigma.
have [Du field_u] := class_u.
have hT := projection_grassmannP T.
have positive_m : (0 < m)%N by apply: leq_trans dimension.
pose c := 8 * s.
have positive_c : 0 < c by rewrite /c mulr_gt0 ?ltr0n.
pose tau := mk2_retracted_tangent_field p j k u W c.
pose honest := fun xi : X => mk2_plane_projection m (Tan Sigma (w (p xi))).
have tau_continuous := mk2_retracted_tangent_field_continuous hT adapted field_u
  positive_c ball_W.
have angle := mk2_8_2_u_a positive_m positive_gamma adapted class_u lipschitz_u.
have tau_angle xi : Hilbert (set_val T - tau xi) <= gamma / 2.
  have [_ bound] := angle _ (mk2_retracted_tangent_field_base p positive_c ball_W xi).
  exact: ltW bound.
have tau_honest xi : N xi <= c -> tau xi = honest xi.
  move=> small; apply: mk2_retracted_tangent_field_agreement.
  exact: le_trans (mk2_adapted_projections_base_bound hT adapted xi) small.
have measure_M : is_measure M.
  exact: (measure_pushforward_is_measure set_val is_V.1).
have measure_mu : is_measure mu := measure_pushforward_is_measure pi measure_M.
have measure_variation : is_measure variation :=
  allard_local_total_first_variation_is_measure is_V.
have measure_tilt : is_measure tilt :=
  (mk2_field_tilt_measures (fun _ => set_val T) measure_M).1.
have compact_ball x t : compact (Ball x t) := @euclidean_closed_metric_ball_compact R n x t.
have in_U t : t < 4*r -> Ball o t `<=` U.
  by move=> ht; exact: centred_open_ball ht include_U.
have constant_continuous : continuous (fun _ : X => (set_val T : HY)).
  exact: cst_continuous.
have finite_centered t : 0 < t < 4*r ->
    (mu (Ball o t) < +oo /\ variation (Ball o t) < +oo /\ tilt (Ball o t) < +oo)%E.
  move=> /andP [_ ht].
  have [finite_mu [finite_tilt _]] := mk2_section8_local_finite is_V constant_continuous
    (compact_ball o t) (in_U t ht).
  split=> //; split=> //.
  exact: finite_variation (compact_ball o t) (in_U t ht).
have scale2 : 0 < 2*s < 2*r by apply/andP; split; lra.
have shortened := @mk2_8_2_q_bad_radius R X o m r gamma mu variation tilt
  measure_mu measure_variation measure_tilt finite_centered dimension positive_gamma
  normalization positive_normalization centered_mass centered_variation centered_tilt
  cylinder (2*s) scale2.
have min_value : Num.min (2*s) r = 2*s by apply/min_idPl; lra.
move=> z bad_z.
rewrite shortened min_value in bad_z.
case: bad_z=> [[cz [dz [rho [/andP [rho_pos rho_lt] witness]]]] z_ball].
split=> //; split=> //; split=> //; exists rho; split.
  by apply/andP; split=> //; lra.
case: witness=> [variation_bad|tilt_bad]; first by left.
right.
pose t := 7 * s.
have ball_6 : Ball z rho `<=` Ball o (6*s).
  by apply: ball_shift z_ball _; lra.
have six_t : 6*s < t by rewrite /t; lra.
have t_U : Ball o t `<=` U by apply: in_U; rewrite /t; lra.
have [mu_eq _ tilt_eq _] := mk2_section8_cut_agreement (fun _ => set_val T) is_V t_U
  six_t ball_6.
have [_ _ field_eq _] := mk2_section8_cut_agreement tau is_V t_U six_t ball_6.
have honest_eq : mk2_field_hilbert_tilt tau M (Ball z rho) = tilt_Sigma (Ball z rho).
  have agree xi : Ball z rho xi -> tau xi = honest xi.
    move=> hxi; apply: tau_honest; apply: le_trans (centred_norm (ball_6 _ hxi)) _.
    by rewrite /c; lra.
  exact: (mk2_field_tilt_agreement M agree).1.
have is_V0 := allard_local_base_cut_varifold is_V (compact_ball o t) t_U.
have compare := mk2_field_hilbert_tilt_compare is_V0 (compact_ball z rho)
  constant_continuous tau_continuous tau_angle.
have comparison : fine (tilt (Ball z rho)) <=
    fine (tilt_Sigma (Ball z rho)) + gamma / 2 * fine (mu (Ball z rho)).
  by move: compare; rewrite tilt_eq field_eq mu_eq honest_eq.
have split_gamma : gamma * fine (mu (Ball z rho)) =
    gamma / 2 * fine (mu (Ball z rho)) + gamma / 2 * fine (mu (Ball z rho)).
  by rewrite -mulrDl -splitr.
have := lt_le_trans tilt_bad comparison.
by rewrite split_gamma ltrD2r.
Qed.

(** Source for [mk2_8_2_u_c]: MK2, Lemma 8.2(u)(c), pp. 35 and 38:
    ||V||(B cap C(T,0,s,s)) <= Gamma (||delta V|| C(T,0,8s,8s)^(m/(m-1)) +
    int_{C(T,0,8s,8s) x G(n,m)} ||S_nat - Tan(Sigma, w(p(xi)))_nat||^2 dV),
    with Gamma = 16 m beta(n) gamma^(-2) determined by m, n and gamma.
    Direct formalisation. *)
Theorem mk2_8_2_u_c :
  exists families : nat, (0 < families)%N /\
  forall (U : set X) (V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R)
      (T : projection_grassmann R n m) (cylinder : set X) (r s gamma normalization : R)
      (p : Hom E Y) (q : Hom E Z) (j : Hom Y E) (k : Hom Z E) (W : set Y) (u : Y -> Z),
    (2 <= m)%N -> 0 < r -> 0 < s < r/2 -> 0 < gamma <= 1 -> 0 < normalization ->
    open U -> metric_open_ball o (4*r) `<=` U -> @allard_local_varifold R n m U V ->
    mk2_adapted_projections (set_val T) p q j k ->
    (forall y, NY y <= 8 * s -> W y) -> norm_class_one NY NZ W u ->
    (forall x y, W x -> W y ->
      NZ (u x - u y) <= (Num.sqrt (8 * m%:R))^-1 * gamma * NY (x - y)) ->
    let M := @allard_local_to_ambient R n m U V in
    let mu := varifold_weight M in
    let variation := @allard_local_total_first_variation R n m U V in
    let tilt := mk2_hilbert_tilt T M in
    (forall C : set X, compact C -> C `<=` U -> (variation C < +oo)%E) ->
    (forall t, 0 < t < 4*r ->
      (1-1/2) * (normalization * t^+m) <= mass mu t /\
      mass mu t <= (1+1/2) * (normalization * t^+m)) ->
    (forall t, 0 < t < 4*r ->
      mass variation t < (gamma / K) * real_power (mass mu t) exponent) ->
    (forall t, 0 < t < 4*r -> mass tilt t < (gamma / K) * mass mu t) ->
    let w x := j x + k (u x) in
    let Sigma := w @` W in
    let squared_Sigma := mk2_field_squared_tilt
      (fun xi : X => mk2_plane_projection m (Tan Sigma (w (p xi)))) M in
    let C8 := mk2_closed_cylinder T o (8 * s) (8 * s) in
    let Gamma := 16 * m%:R * families%:R / gamma^+2 in
    1 <= Gamma /\
    (mu (menne_approximation_bad_set mu variation tilt m cylinder r gamma `&`
        mk2_closed_cylinder T o s s) <=
      Gamma%:E * (extended_positive_power (variation C8) exponent^-1 +
        squared_Sigma C8))%E.
Proof.
have [families [positive_families cover]] := @mk2_8_2_witness_cover_mass R n.
exists families; split=> //.
move=> U V T cylinder r s gamma normalization p q j k W u dimension positive_r s_range
  /andP [positive_gamma gamma_le1] positive_normalization open_U include_U is_V adapted
  ball_W class_u lipschitz_u M mu variation tilt finite_variation centered_mass
  centered_variation centered_tilt w Sigma squared_Sigma C8 Gamma.
have local_b := mk2_8_2_u_b (cylinder := cylinder) dimension positive_r s_range positive_gamma
  positive_normalization open_U include_U is_V adapted ball_W class_u lipschitz_u
  finite_variation centered_mass centered_variation centered_tilt.
have /andP [positive_s s_small] := s_range.
have [Du field_u] := class_u.
have hT := projection_grassmannP T.
pose c := 8 * s.
have positive_c : 0 < c by rewrite /c mulr_gt0 ?ltr0n.
pose tau := mk2_retracted_tangent_field p j k u W c.
pose honest := fun xi : X => mk2_plane_projection m (Tan Sigma (w (p xi))).
have tau_continuous := mk2_retracted_tangent_field_continuous hT adapted field_u
  positive_c ball_W.
have tau_projector := mk2_retracted_tangent_field_projector hT adapted field_u
  positive_c ball_W.
have tau_honest xi : N xi <= c -> tau xi = honest xi.
  move=> small; apply: mk2_retracted_tangent_field_agreement.
  exact: le_trans (mk2_adapted_projections_base_bound hT adapted xi) small.
have compact_ball x t : compact (Ball x t) := @euclidean_closed_metric_ball_compact R n x t.
pose t := 7 * s.
pose d := 6 * s.
have dt : d < t by rewrite /d /t; lra.
have sub_C8 : Ball o d `<=` C8.
  move=> x hx.
  have hx_norm : N (x - o) <= d by rewrite subr0; exact: centred_norm hx.
  have d8 : d <= 8 * s by rewrite /d; lra.
  have nonexpansion := @mk2_cylinder_projection_nonexpansion R n m T (x - o).
  split.
  - exact: le_trans (le_trans nonexpansion.1 hx_norm) d8.
  - exact: le_trans (le_trans nonexpansion.2 hx_norm) d8.
have t_U : Ball o t `<=` U.
  by apply: centred_open_ball include_U; rewrite /t; lra.
have d_honest A : A `<=` Ball o d -> forall xi, A xi -> tau xi = honest xi.
  move=> sub_A xi hxi; apply: tau_honest.
  by apply: le_trans (centred_norm (sub_A _ hxi)) _; rewrite /c /d; lra.
pose V0 := @allard_local_base_cut R n m U V (Ball o t).
pose mu0 := varifold_weight V0.
pose delta0 := total_first_variation V0.
pose tilt0 := mk2_field_hilbert_tilt tau V0.
pose squared0 := mk2_field_squared_tilt tau V0.
have is_V0 := allard_local_base_cut_varifold is_V (compact_ball o t) t_U.
have [measure_mu0 radon_mu0] := allard_3_1 is_V0.
have [_ [measure_squared0 radon_squared0]] := mk2_field_tilt_radon tau_continuous is_V0.
have measure_delta0 := total_first_variation_is_measure is_V0.
have regular_delta0 := total_first_variation_borel_regular is_V0.
pose B := menne_approximation_bad_set mu variation tilt m cylinder r gamma.
pose A := B `&` mk2_closed_cylinder T o s s.
have A_ball : A `<=` B `&` Ball o (2*s).
  move=> x [bx cx]; split=> //.
  have inclusion := @mk2_8_2_s_cylinder_in_ball R n m T 1 s (lexx _) (ltW positive_s).
  by rewrite mul1r in inclusion; exact: inclusion.
have A_d : A `<=` Ball o d.
  move=> x hx; have [_ hx2] := A_ball x hx.
  by apply: ball_monotone hx2; rewrite /d; lra.
have witnesses x : A x -> exists rho, 0 < rho < 5*s /\ Ball x rho `<=` Ball o d /\
    (menne_variation_bad_ball mu0 delta0 m gamma x rho \/
     gamma / 2 * fine (mu0 (Ball x rho)) < fine (tilt0 (Ball x rho))).
  move=> hA.
  have [_ [x_ball [_ [rho [/andP [rho_pos rho_le] alternatives]]]]] :=
    local_b x (A_ball x hA).
  have ball_d : Ball x rho `<=` Ball o d.
    by apply: ball_shift x_ball _; rewrite /d; lra.
  exists rho; split; first by apply/andP; split=> //; lra.
  split; first exact: ball_d.
  have [mu_eq variation_eq field_eq _] := mk2_section8_cut_agreement tau is_V t_U dt ball_d.
  have honest_eq : mk2_field_hilbert_tilt tau M (Ball x rho) =
      mk2_field_hilbert_tilt honest M (Ball x rho).
    exact: (mk2_field_tilt_agreement M (d_honest _ ball_d)).1.
  case: alternatives=> [variation_bad|tilt_bad].
  - left; rewrite /menne_variation_bad_ball /mu0 /delta0 mu_eq variation_eq.
    exact: variation_bad.
  - by right; rewrite /mu0 /tilt0 mu_eq field_eq honest_eq.
have holder x rho : A x -> 0 < rho < 5*s -> Ball x rho `<=` Ball o d ->
    fine (tilt0 (Ball x rho))^+2 <=
      2 * m%:R * fine (mu0 (Ball x rho)) * fine (squared0 (Ball x rho)).
  move=> _ _ _.
  exact: (mk2_field_squared_tilt_bound is_V0 (compact_ball x rho) tau_continuous
    tau_projector).
have [_ variation_d _ squared_d] :=
  mk2_section8_cut_agreement tau is_V t_U dt (@subset_refl X (Ball o d)).
have honest_d : mk2_field_squared_tilt tau M (Ball o d) = squared_Sigma (Ball o d).
  exact: (mk2_field_tilt_agreement M (d_honest _ (@subset_refl X (Ball o d)))).2.
have d_U : Ball o d `<=` U.
  by apply: subset_trans t_U; apply: ball_monotone; exact: ltW.
have finite_values : (mu0 (Ball o d) < +oo /\ delta0 (Ball o d) < +oo /\
    squared0 (Ball o d) < +oo)%E.
  split; first exact (@radon_compact_finite R X _ radon_mu0 _ (compact_ball o d)).
  split; last exact (@radon_compact_finite R X _ radon_squared0 _ (compact_ball o d)).
  rewrite /delta0 variation_d.
  exact: finite_variation (Ball o d) (compact_ball o d) d_U.
have variation_finite : variation (Ball o d) \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative
    (allard_local_total_first_variation_is_measure is_V) _)).
  exact: finite_variation (Ball o d) (compact_ball o d) d_U.
have measure_squared : is_measure squared_Sigma := (mk2_field_tilt_measures honest
  (measure_pushforward_is_measure set_val is_V.1)).2.
have squared_finite : squared_Sigma (Ball o d) \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_squared _)) -honest_d.
  have [_ [_ finite]] := mk2_section8_local_finite is_V tau_continuous
    (compact_ball o d) d_U.
  exact: finite.
pose a := real_power (fine (variation (Ball o d))) exponent^-1.
pose b := fine (squared_Sigma (Ball o d)).
have a0 : 0 <= a := real_power_nonnegative _ _.
have b0 : 0 <= b.
  rewrite /b -lee_fin (fineK squared_finite); exact: measure_nonnegative.
have [Gamma1 beta_pos real_bound] := mk2_8_2_u_c_constant dimension positive_families
  positive_gamma gamma_le1 a0 b0.
have Gamma0 : 0 <= Gamma := le_trans ler01 Gamma1.
have variation_le := @measure_mono R X variation
  (allard_local_total_first_variation_is_measure is_V) (Ball o d) C8 sub_C8.
have squared_le := @measure_mono R X squared_Sigma measure_squared (Ball o d) C8 sub_C8.
have positive_radius : 0 < 5*s by lra.
have positive_half : 0 < gamma / 2 by rewrite divr_gt0.
have bound := cover m mu0 delta0 tilt0 squared0 A (Ball o d) (5*s) gamma (gamma / 2)
  dimension positive_radius positive_gamma positive_half measure_mu0 measure_delta0
  measure_squared0 regular_delta0 (radon_borel_regular measure_squared0 radon_squared0)
  finite_values witnesses holder.
have [mass_A _ _ _] := mk2_section8_cut_agreement tau is_V t_U dt A_d.
rewrite /mu0 mass_A /delta0 variation_d /squared0 squared_d honest_d in bound.
split; first exact: Gamma1.
apply: le_trans bound _.
apply: le_trans (_ : (Gamma * (a + b))%:E <= _)%E.
  rewrite lee_fin; exact: real_bound.
rewrite EFinM EFinD.
apply: lee_wpmul2l; first by rewrite lee_fin; exact: Gamma0.
rewrite -[in (real_power _ _)%:E]/(extended_positive_power
  ((fine (variation (Ball o d)))%:E) exponent^-1) (fineK variation_finite) /b
  (fineK squared_finite).
exact: (leeD (extended_positive_power_monotone (measure_nonnegative
  (allard_local_total_first_variation_is_measure is_V) _) variation_le beta_pos)
  squared_le).
Qed.

End Section8GeometricTilt.
