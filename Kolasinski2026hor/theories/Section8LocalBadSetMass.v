(** MK2, Lemma 8.2(r) on an open Euclidean domain.
    Shorten the witnesses using (q) before taking a
    compact restriction. Every shortened witness lies
    where that restriction preserves the two tilt measures,
    the weight and the total first variation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology lra.
From Federer Require Import EuclideanInnerProduct InnerMetric InnerNorm MetricClosedBalls
  CoveringFamilyUP EuclideanClosedBallCompact MeasureUP MeasureBasic MeasurePushforward
  MeasureDensity RadonMeasureUP RadonBorelRegularity ContinuousRadonDensity
  MetricDensities PositiveRadiusEventualCongruence RealPower ExtendedPositivePower
  SummableRealFunctionUP MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional
  AllardLocalVarifolds AllardLocalFirstVariation.
From Menne2012 Require Import ApproximationBadSet.
From MK2 Require Import BadSetGoodScales BadSetCoverMass HeightCylinderGeometry
  Section8TiltMeasures Section8TiltBallBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Section8LocalBadSetMass.
Variables (R : realType) (n m : nat).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation Ball := (@metric_closed_ball R X).
Local Notation o := (0%R : X).
Local Notation exponent := (1 - (m%:R : R)^-1).
Local Notation K := ((4 : R)^+m.+1).
Local Notation mass measure t := (fine (measure (Ball o t))).

Theorem mk2_8_2_r_open_domain :
  exists N : nat, (0 < N)%N /\
  forall (U : set X) (V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R)
      (T : projection_grassmann R n m) (cylinder : set X) (r s gamma normalization : R),
    (2 <= m)%N -> 0 < r -> 0 < s < 2*r -> 0 < gamma <= 1 ->
    0 < normalization -> open U -> metric_open_ball o (4*r) `<=` U ->
    @allard_local_varifold R n m U V ->
    let M := @allard_local_to_ambient R n m U V in
    let mu := varifold_weight M in
    let variation := @allard_local_total_first_variation R n m U V in
    let tilt := mk2_hilbert_tilt T M in
    let squared_tilt := mk2_squared_tilt T M in
    (forall C : set X, compact C -> C `<=` U -> (variation C < +oo)%E) ->
    (forall t, 0 < t < 4*r ->
      (1-1/2) * (normalization * t^+m) <= mass mu t /\
      mass mu t <= (1+1/2) * (normalization * t^+m)) ->
    (forall t, 0 < t < 4*r ->
      mass variation t < (gamma / K) * real_power (mass mu t) exponent) ->
    (forall t, 0 < t < 4*r -> mass tilt t < (gamma / K) * mass mu t) ->
    let W := mk2_closed_cylinder T o (3*s) (3*s) in
    (mu (menne_approximation_bad_set mu variation tilt m cylinder r gamma `&` Ball o s) <=
      (4 * m%:R * N%:R / (gamma^+2))%:E *
        (extended_positive_power (variation W) exponent^-1 + squared_tilt W))%E.
Proof.
have [N [positive_N cover]] := @mk2_8_2_r_shortened_bad_set R n.
exists N; split=> //.
move=> U V T cylinder r s gamma normalization dimension positive_r scale gamma_range
  positive_normalization open_U include_U is_V /= finite_variation
  centered_mass centered_variation centered_tilt.
pose M := @allard_local_to_ambient R n m U V.
pose mu := varifold_weight M.
pose variation := @allard_local_total_first_variation R n m U V.
pose tilt := mk2_hilbert_tilt T M.
pose squared := mk2_squared_tilt T M.
pose cut C := @allard_local_base_cut R n m U V C.
pose W := mk2_closed_cylinder T o (3*s) (3*s).
have measure_M : is_measure M.
  exact: (measure_pushforward_is_measure set_val is_V.1).
have measure_mu : is_measure mu := measure_pushforward_is_measure pi measure_M.
have measure_variation : is_measure variation := allard_local_total_first_variation_is_measure is_V.
have measure_tilt : is_measure tilt.
  apply: (@measure_pushforward_is_measure R GB X pi).
  exact: (@measure_with_density_is_measure R GB M measure_M _
    (@continuous_radon_density_nonnegative R GB M measure_M (mk2_hilbert_tilt_weight T)
      (fun z => inner_norm_nonnegative _ _))).
have measure_squared : is_measure squared.
  apply: (@measure_pushforward_is_measure R GB X pi).
  exact: (@measure_with_density_is_measure R GB M measure_M _
    (@continuous_radon_density_nonnegative R GB M measure_M (mk2_squared_tilt_weight T)
      (fun z => sqr_ge0 _))).
have interior_ball t d : t < d -> Ball o t `<=` interior (Ball o d).
  move=> td x hx.
  have radius_positive : 0 < d-t by rewrite subr_gt0.
  apply: (metricType_numDomainType.nbhs_mdistP x _).2.
  exists (d-t)=> // y hy.
  have tri := metric_triangle o x y.
  change (is_true (mdist o x <= t)) in hx.
  change (is_true (mdist x y < d-t)) in hy.
  change (mdist o y <= d); lra.
have compact_ball t : compact (Ball o t) := @euclidean_closed_metric_ball_compact R n o t.
have in_U t : t < 4*r -> Ball o t `<=` U.
  move=> ht x hx; apply: include_U.
  exact: le_lt_trans hx ht.
have finite_centered t : 0 < t < 4*r ->
    (mu (Ball o t) < +oo /\ variation (Ball o t) < +oo /\ tilt (Ball o t) < +oo)%E.
  move=> /andP [_ ht].
  have is_cut := allard_local_base_cut_varifold is_V (compact_ball t) (in_U t ht).
  have [_ radon_mu] := allard_3_1 is_cut.
  have [[_ radon_tilt] _] := mk2_section8_tilt_radon T is_cut.
  have inside : (pi @^-1` Ball o t) `<=` pi @^-1` Ball o t by [].
  split.
  - change (M (pi @^-1` Ball o t) < +oo)%E.
    have eq_cut : cut (Ball o t) (pi @^-1` Ball o t) = M (pi @^-1` Ball o t).
      exact: (@allard_local_base_cut_agreement R n m U V (Ball o t) _ inside).
    rewrite -eq_cut.
    exact (@radon_compact_finite R X _ radon_mu _ (compact_ball t)).
  - split; first exact (finite_variation _ (compact_ball t) (in_U t ht)).
    change (measure_with_density M (real_total_integrand (mk2_hilbert_tilt_weight T))
      (pi @^-1` Ball o t) < +oo)%E.
    pose f := real_total_integrand (mk2_hilbert_tilt_weight T).
    have eq_cut : measure_with_density (cut (Ball o t)) f (pi @^-1` Ball o t) =
        measure_with_density M f (pi @^-1` Ball o t).
      exact: (@allard_local_base_cut_density_agreement R n m U V (Ball o t) _ f is_V
        (compact_ball t) (in_U t ht) inside).
    change (measure_with_density M f (pi @^-1` Ball o t) < +oo)%E.
    rewrite -eq_cut.
    exact (@radon_compact_finite R X _ radon_tilt _ (compact_ball t)).
have shortened := @mk2_8_2_q_bad_radius R X o m r gamma mu variation tilt
  measure_mu measure_variation measure_tilt finite_centered dimension (andP gamma_range).1
  normalization positive_normalization centered_mass centered_variation centered_tilt cylinder s scale.
change (mu (menne_approximation_bad_set mu variation tilt m cylinder r gamma `&` Ball o s) <=
  (4 * m%:R * N%:R / (gamma^+2))%:E *
    (extended_positive_power (variation W) exponent^-1 + squared W))%E.
rewrite shortened.
pose q := Num.min s r.
pose d := s+2*q.
pose t := (d+4*r)/2.
have q_positive : 0 < q by rewrite /q lt_min (andP scale).1 positive_r.
have q_le_s : q <= s by rewrite /q ge_min lexx.
have q_le_r : q <= r by rewrite /q ge_min lexx orbT.
have d_small : d < 4*r by rewrite /d; have := (andP scale).2; lra.
have dt : d < t by rewrite /t; lra.
have t_small : t < 4*r by rewrite /t; lra.
have sub_ball : Ball o d `<=` interior (Ball o t) := interior_ball d t dt.
pose V0 := cut (Ball o t).
pose mu0 := varifold_weight V0.
pose delta0 := total_first_variation V0.
pose tilt0 := mk2_hilbert_tilt T V0.
pose squared0 := mk2_squared_tilt T V0.
have is_V0 := allard_local_base_cut_varifold is_V (compact_ball t) (in_U t t_small).
have [measure_mu0 radon_mu0] := allard_3_1 is_V0.
have [ _ [measure_squared0 radon_squared0]] := mk2_section8_tilt_radon T is_V0.
have measure_delta0 := total_first_variation_is_measure is_V0.
have regular_delta0 := total_first_variation_borel_regular is_V0.
have same A : A `<=` Ball o d ->
    [ /\ mu0 A = mu A, delta0 A = variation A, tilt0 A = tilt A & squared0 A = squared A ].
  move=> sub_A.
  have sub_interior := subset_trans sub_A sub_ball.
  have sub_p : (pi @^-1` A) `<=` pi @^-1` Ball o t.
    move=> z hz; change (Ball o t z.1).
    exact: (@interior_subset X (Ball o t) z.1 (sub_interior z.1 hz)).
  split.
  - exact: (@allard_local_base_cut_agreement R n m U V (Ball o t) _ sub_p).
  - symmetry; exact: (@allard_local_total_first_variationE R n m U V is_V (Ball o t)
      A (compact_ball t) (in_U t t_small) sub_interior).
  - exact: (@allard_local_base_cut_density_agreement R n m U V (Ball o t) _
      (real_total_integrand (mk2_hilbert_tilt_weight T)) is_V (compact_ball t) (in_U t t_small) sub_p).
  - exact: (@allard_local_base_cut_density_agreement R n m U V (Ball o t) _
      (real_total_integrand (mk2_squared_tilt_weight T)) is_V (compact_ball t) (in_U t t_small) sub_p).
have placement x rho : Ball o s x -> 0 < rho < 2*q -> Ball x rho `<=` Ball o d.
  move=> hx /andP [_ htop] y hy.
  have tri := metric_triangle o x y.
  change (is_true (mdist o x <= s)) in hx.
  change (is_true (mdist x y <= rho)) in hy.
  change (mdist o y <= d); rewrite /d; lra.
have density_eq x : Ball o s x -> upper_metric_density m mu0 x = upper_metric_density m mu x.
  move=> hx; rewrite /upper_metric_density.
  apply: (positive_radius_limits_eventual_congr q_positive _).1=> a /andP [ap atop].
  have small : 0 < a < 2*q by apply/andP; split=> //; lra.
  have [eq_mass _ _ _] := same _ (placement x a hx small).
  by rewrite /metric_ball_density eq_mass.
have witness_eq x rho (hs : Ball o s x) (hscale : 0 < rho < 2*q) :
    menne_bad_ball_witness mu0 delta0 tilt0 m gamma x rho <->
    menne_bad_ball_witness mu variation tilt m gamma x rho.
  have [mass_eq variation_eq tilt_eq _] := same _ (placement x rho hs hscale).
  by rewrite /menne_bad_ball_witness /menne_variation_bad_ball /menne_tilt_bad_ball
    mass_eq variation_eq tilt_eq.
pose bad := menne_approximation_bad_set mu0 delta0 tilt0 m cylinder q gamma `&` Ball o s.
have local_bad : menne_approximation_bad_set mu variation tilt m cylinder q gamma `&` Ball o s = bad.
  apply/seteqP; split.
  - move=> x [[cx [positive_density [rho [hscale witness]]]] hs].
    rewrite -(density_eq x hs) in positive_density.
    by split=> //; split=> //; split=> //; exists rho; split=> //; apply/(witness_eq x rho hs hscale).
  - move=> x [[cx [positive_density [rho [hscale witness]]]] hs].
    rewrite (density_eq x hs) in positive_density.
    by split=> //; split=> //; split=> //; exists rho; split=> //; apply/(witness_eq x rho hs hscale).
have sub_small : Ball o s `<=` Ball o d.
  by move=> x hx; apply: le_trans hx _; rewrite /d lerDl mulr_ge0 ?ler0n ?ltW.
rewrite local_bad.
have sub_bad : bad `<=` Ball o d by move=> x [_ hx]; exact: sub_small hx.
have [eq_bad _ _ _] := same _ sub_bad.
rewrite -eq_bad.
have [ _ eq_delta _ eq_squared] := same (Ball o d) (@subset_refl X (Ball o d)).
have finite_values : (mu0 (Ball o d) < +oo /\ delta0 (Ball o d) < +oo /\
    squared0 (Ball o d) < +oo)%E.
  split; first exact (@radon_compact_finite R X _ radon_mu0 _ (compact_ball d)).
  split; last exact (@radon_compact_finite R X _ radon_squared0 _ (compact_ball d)).
  rewrite eq_delta.
  exact: finite_variation (Ball o d) (compact_ball d) (in_U d d_small).
have h := cover m mu0 delta0 tilt0 squared0 o cylinder (Ball o d) s r gamma
  dimension (andP scale).1 positive_r gamma_range measure_mu0 measure_delta0 measure_squared0 regular_delta0
  (radon_borel_regular measure_squared0 radon_squared0) finite_values placement
  (fun x rho _ _ => mk2_section8_squared_tilt_bound T is_V0
    (@euclidean_closed_metric_ball_compact R n x rho)).
apply: le_trans h _.
have sub_W : Ball o d `<=` W.
  move=> x hx.
  have hx_norm : inner_norm P (x-o) <= d.
    by rewrite -inner_normN opprB; exact: hx.
  have d3 : d <= 3*s by rewrite /d; lra.
  have bound := @mk2_cylinder_projection_nonexpansion R n m T (x-o).
  split.
  - exact: le_trans (le_trans bound.1 hx_norm) d3.
  - exact: le_trans (le_trans bound.2 hx_norm) d3.
have [_ [fin_delta fin_squared]] := finite_values.
have finite_delta : delta0 (Ball o d) \is a fin_num.
  by rewrite (ge0_fin_numE (measure_nonnegative measure_delta0 _)).
have finite_squared : squared0 (Ball o d) \is a fin_num.
  by rewrite (ge0_fin_numE (measure_nonnegative measure_squared0 _)).
have beta_pos : 0 < exponent^-1.
  have m_gt : 1 < (m%:R : R) by rewrite ltr1n.
  by rewrite invr_gt0 subr_gt0 invf_lt1 ?(lt_trans ltr01 m_gt).
rewrite EFinM EFinD -[in (real_power _ _)%:E]/(extended_positive_power
  ((fine (delta0 (Ball o d)))%:E) exponent^-1)
  (fineK finite_delta) (fineK finite_squared) eq_delta eq_squared.
apply: lee_wpmul2l.
  by rewrite lee_fin; apply: divr_ge0; [rewrite !mulr_ge0 ?ler0n | exact: sqr_ge0].
have variation_le := @measure_mono R X variation measure_variation (Ball o d) W sub_W.
have squared_le := @measure_mono R X squared measure_squared (Ball o d) W sub_W.
exact: (leeD (extended_positive_power_monotone (measure_nonnegative measure_variation _)
  variation_le beta_pos) squared_le).
Qed.

End Section8LocalBadSetMass.
