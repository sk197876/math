(** Menne (2010), proof of Lemma 3.12(1)–(2), pp. 387–389.
    Prove both assertions when the ratio of the tested radius or
    point distance to the target radius is bounded below. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm Hom
  MetricSubsetBackground MetricClosedBalls CoveringFamilyUP EuclideanBallVolume MetricDensities
  MeasureBasic NonnegativeSum RealPower.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalVarifoldOpenRestriction AllardLocalFirstVariation AllardLocalWeightRegularity AllardCompactnessStatement.
From Menne2010 Require Import MultilayerStatements MultilayerHeightRestriction MultilayerHeightNormalisation
  MultilayerUniformOffsetSmallness MultilayerUniformHeightMass MultilayerUniformHeightPoint MultilayerVariableOffset.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerHeightBoundedRatios.
Variables (R : realType) (k l : nat).
Local Notation n := (k.+1+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation G := (projection_grassmann R n k.+1).
Local Notation pi := (@grassmann_bundle_point R n k.+1).
Local Notation L W := (@metric_subset R GB (pi @^-1` W)).
Local Notation P T := (set_val T : Hom E E).
Local Notation B y r := (@metric_open_ball R X y r).
Local Notation K y r := (@metric_closed_ball R X y r).
Local Notation U F r := (\bigcup_(x in [set` F]) B x r).
Local Notation W F r := (\bigcup_(x in [set` F]) K x r).
Local Notation C F z T s t := (\bigcup_(x in [set` F]) @menne_cone_part R k.+1 l T s x (x+z) t).
Local Notation omega := (euclidean_unit_ball_volume R k.+1).
Local Notation power := (1-k.+1%:R^-1).

Theorem menne_3_12_height_bounded_ratios (Q : nat) (M delta1 delta2 s s0 lambda b : R) :
  (0 < l)%N -> (0 < Q)%N -> 0 < M -> 0 < delta1 < 1 -> 0 < delta2 <= 1 -> 0 <= s0 < 1 -> 0 <= s < 1 ->
  @menne_3_12_lambda R k.+1 delta2 s0 lambda -> 0 < b ->
  exists epsilon : R, 0 < epsilon /\
  forall (O : set X) (V : set (L O) -> \bar R) (F : {fset X}) (T : G) (d t r : R) (zeta : E),
    let mu := local_varifold_weight V in
    let variation := allard_local_total_first_variation V in
    F != fset0 -> (#|`F| <= Q)%N -> U F r `<=` O -> 0 <= d -> 0 < t -> d <= M*t -> d+t <= r ->
    is_local_integral_varifold V -> menne_locally_bounded_variation V ->
    (forall x y, x \in F -> y \in F -> P T (y-x) = 0) -> N zeta <= d -> P T zeta = zeta ->
    nonnegative_sum [set` F] (lower_metric_density k.+1 mu) = (Q%:R)%:E ->
    (forall x, x \in F -> (mu (B x r) <= (M*omega*r^+k.+1)%:E)%E) ->
    (forall x p, x \in F -> 0 < p < r -> menne_good_ball mu variation (menne_local_tilt T V) epsilon x p) ->
    (mu (C F zeta T s0 t) <= ((Q%:R+1-delta2)*omega*t^+k.+1)%:E)%E ->
    (forall tau, b*t <= tau <= lambda*t -> (mu (W F tau) <= ((Q%:R+delta1)*omega*tau^+k.+1)%:E)%E) /\
    (forall (y : X) (h : R), b*t <= h -> (exists x, x \in F /\ mdist x y <= lambda*t/2) ->
      (forall z, z \in F -> h <= mdist z y) ->
      (forall p, 0 < p < delta1*h -> ((delta1*omega * p^+k.+1)%:E <= mu (K y p))%E) ->
      exists2 z, z \in F & s*N (y-z) <= N (P T (y-z))).
Proof.
move=> l0 Q0 M0 delta1_range delta2_range s0_range s_range lambda_condition b0.
have [delta10 delta11] := andP delta1_range.
have [s_nonneg s1] := andP s_range.
have [/andP[lambda0 lambda1] _] := lambda_condition.
have omega0 := (@euclidean_unit_ball_volumeE R k.+1).2.
pose M' := Q%:R*(2*M).
have M'_nonneg : 0 <= M' by rewrite /M' !mulr_ge0 ?ler0n ?ltW.
have M_M' : M <= M'.
  have twice : M <= 2*M by rewrite -[M in leLHS]mul1r ler_pM2r ?M0 ?ler1n.
  have enough : 1 <= (Q%:R : R) by rewrite ler1n.
  by apply: le_trans twice _; rewrite /M' -[2*M in leLHS]mul1r ler_pM2r ?mulr_gt0 ?ltr0n.
pose a := (1+M')^-1.
have a0 : 0 < a by rewrite /a invr_gt0; exact: ltr_wpDr M'_nonneg ltr01.
pose D : R := 2*Q%:R.
pose L0 := D+(2+2*D)*Q%:R+1.
have L0_nonneg : 0 <= L0 by rewrite /L0 /D !addr_ge0 ?mulr_ge0 ?ler0n.
have volume0 := mulr_ge0 M'_nonneg (ltW omega0).
pose h0 := b*a.
pose p0 := Num.min (delta1*h0) (1/2).
have h0_positive : 0 < h0 := mulr_gt0 b0 a0.
have p0_positive : 0 < p0 by rewrite /p0 lt_min mulr_gt0 ?delta10 ?h0_positive // divr_gt0 ?ltr0n.
have p0_mass : p0 <= delta1*h0 by rewrite /p0 ge_min lexx.
have p0_half : p0 <= 1/2 by rewrite /p0 ge_min lexx orbT.
have [T0] := @menne_3_11_reference_plane R k l.
have [e_mass [e_mass0 mass_limit]] := @menne_3_12_uniform_normalised_mass R k l T0 Q delta1 delta2 s0 lambda a b (M'*omega) L0
  delta1_range delta2_range s0_range lambda_condition a0 b0 volume0 L0_nonneg.
have [e_point [e_point0 point_limit]] := @menne_3_12_uniform_normalised_point R k l T0 Q delta1 delta2 s0 s lambda a h0 p0
  (delta1*omega) (M'*omega) L0 delta1_range delta2_range s0_range lambda_condition s1 a0 h0_positive p0_positive
  (mulr_gt0 delta10 omega0) volume0 L0_nonneg.
pose limit := Num.min e_mass e_point.
have limit0 : 0 < limit by rewrite /limit lt_min e_mass0 e_point0.
pose factor := 1+Q%:R*real_power (M'*omega) power+Q%:R*Q%:R*(M'*omega).
have factor0 : 0 < factor.
  have variation0 : 0 <= Q%:R*real_power (M'*omega) power :=
    mulr_ge0 (ler0n R Q) (real_power_nonnegative _ _).
  have tilt0 : 0 <= Q%:R*Q%:R*(M'*omega) := mulr_ge0 (mulr_ge0 (ler0n R Q) (ler0n R Q)) volume0.
  rewrite /factor -addrA.
  exact: ltr_wpDr (addr_ge0 variation0 tilt0) ltr01.
pose target := limit/factor.
have target0 : 0 < target := divr_gt0 limit0 factor0.
have target_product : target*factor = limit by rewrite /target divfK ?gt_eqF.
have [epsilon [epsilon0 restrict_height]] := @menne_3_12_restrict_height_data R k l Q M delta1 target
  l0 Q0 M0 (andb_true_intro (conj delta10 (ltW delta11))) target0.
exists epsilon; split=> // O V F T d t r zeta mu variation nonempty card_F O_r d0 t0 dt_M dt_r integral_V bounded_V
  flat zeta_norm zeta_plane density_sum mass small upper.
pose rho := d+t.
pose c := rho^-1.
pose A := @allard_local_to_ambient R n k.+1 (U F rho) (@allard_local_open_restrict R n k.+1 O (U F rho) V).
have rho0 : 0 < rho := ltr_wpDl d0 t0.
have c0 : 0 < c by rewrite /c invr_gt0.
have dt_M' := le_trans dt_M (@ler_wpM2r R t (ltW t0) _ _ M_M').
have [integral_A mass_A weight_A lower_A small_A] := @restrict_height O V F T d t r card_F O_r d0 t0 dt_r
  integral_V bounded_V flat density_sum mass small.
have shift_dist (x : X) : mdist x (x+zeta : X) <= d.
  by rewrite metric_sym inner_metric_distanceE addrAC subrr add0r.
have cone_inside : C F zeta T s0 t `<=` U F rho.
  move=> y [x Fx [close _]]; exists x=> //.
  exact: le_lt_trans (metric_triangle x (x+zeta : X) y) (ler_ltD (shift_dist x) close).
have cone_A : (varifold_weight A (C F zeta T s0 t) <= ((Q%:R+1-delta2)*omega*t^+k.+1)%:E)%E.
  by rewrite weight_A.
have [F' [V' [zeta' [prepared cone_upper closed_mass points]]]] :=
  @menne_3_12_normalise_parallel_height R k l F T T0 A zeta Q M' delta1 delta2 s0 target d t
    l0 nonempty card_F M'_nonneg (ltW target0) d0 t0 dt_M' integral_A mass_A flat zeta_norm zeta_plane lower_A small_A cone_A.
rewrite -/factor target_product in prepared.
have data_weaken e' : limit <= e' -> @menne_3_11_normalised_data R k l T0 Q delta1 0 a (M'*omega) L0 e'
    F' (fun x => x+zeta') V' (c*d) (c*t).
  move=> le_e.
  have [t_bounds radii F_nonempty F_card bounds centre_slope image_slope displacement integral total lower variation_small tilt_small] := prepared.
  constructor=> //.
  - by apply: le_trans variation_small _; rewrite lee_fin.
  - by move=> g compact_g unit_g; exact: le_trans (tilt_small g compact_g unit_g) le_e.
have data_mass : @menne_3_11_normalised_data R k l T0 Q delta1 0 a (M'*omega) L0 e_mass
    F' (fun x => x+zeta') V' (c*d) (c*t).
  by apply: data_weaken; rewrite /limit ge_min lexx.
have data_point : @menne_3_11_normalised_data R k l T0 Q delta1 0 a (M'*omega) L0 e_point
    F' (fun x => x+zeta') V' (c*d) (c*t).
  by apply: data_weaken; rewrite /limit ge_min lexx orbT.
have ct0 := mulr_gt0 c0 t0.
have ct1 := (andP (offset_target_bounds prepared)).2.
have c_rho : c*rho = 1 by rewrite /c mulVf ?gt_eqF.
have power0 : 0 < c^+k.+1 := exprn_gt0 _ c0.
have power_pos : (0 < (c^+k.+1)%:E)%E by rewrite lte_fin.
have scaled_coefficient (m p : R) : (m*(c * p)^+k.+1)%:E = ((c^+k.+1)%:E*(m * p^+k.+1)%:E)%E.
  by rewrite -EFinM exprMn; congr (_%:E); ring.
split.
- move=> tau /andP[tau_low tau_high].
  have ratio : b*(c*t) <= c*tau <= lambda*(c*t).
    by rewrite [b*(c*t)]mulrCA [lambda*(c*t)]mulrCA !ler_pM2l // tau_low tau_high.
  have upper_tau : lambda*(c*t) < 1.
    apply: lt_le_trans _ ct1; by rewrite -{2}(mul1r (c*t)) ltr_pM2r.
  have tau_range : 0 <= c*tau < 1.
    apply/andP; split; last exact: le_lt_trans (andP ratio).2 upper_tau.
    exact: le_trans (mulr_ge0 (ltW b0) (ltW ct0)) (andP ratio).1.
  have tau_in : tau < rho by rewrite -(@ltr_pM2l R c c0) c_rho; exact: (andP tau_range).2.
  have W_in : W F tau `<=` U F rho by move=> y [x Fx close]; exists x=> //; exact: le_lt_trans close tau_in.
  have bound := mass_limit _ _ _ _ _ _ data_mass ratio cone_upper.
  by move: bound; rewrite closed_mass // scaled_coefficient lee_pmul2l ?fin_numE // weight_A.
- move=> y h h_low [x [Fx x_close]] all_far mass_near.
  apply: contrapT=> failed.
  have all_fail z : z \in F -> N (P T (y-z)) < s*N (y-z).
    move=> Fz; rewrite ltNge; apply/negP=> ok; apply: failed.
    by exists z.
  have x_half : mdist x y <= t/2.
    have lambda_bound : lambda*t <= t.
      by rewrite -{2}(mul1r t) ler_pM2r // (ltW lambda1).
    apply: le_trans x_close _.
    have half_factor0 : 0 <= (2:R)^-1 by rewrite invr_ge0 ler0n.
    exact: (@ler_wpM2r R 2^-1 half_factor0 _ _ lambda_bound).
  have [y' [x' [Fx' dist_equal slope_failed local_mass]]] := points y (Sub x Fx) h s s_nonneg x_half
    (fun z Fz => conj (all_far z Fz) (all_fail z Fz)).
  have closest : exists z, z \in F' /\ mdist z y' <= lambda*(c*t)/2.
    exists x'; split=> //; rewrite dist_equal (mulrCA lambda c) -mulrA.
    exact: (@ler_wpM2l R c (ltW c0) _ _ x_close).
  have h_scaled : h0 <= c*h.
    apply: le_trans (@ler_wpM2l R b (ltW b0) _ _ (andP (offset_target_bounds prepared)).1) _.
    rewrite mulrCA; exact: (@ler_wpM2l R c (ltW c0) _ _ h_low).
  have mass' p : 0 < p < p0 -> (((delta1*omega) * p^+k.+1)%:E <= varifold_weight V' (K y' p))%E.
    move=> /andP[p_positive p_small].
    pose u := p/c.
    have u0 : 0 < u := divr_gt0 p_positive c0.
    have scale_u : c*u = p by rewrite mulrC /u divfK ?gt_eqF.
    have p_half := lt_le_trans p_small p0_half.
    have u_small : u < delta1*h.
      rewrite -(@ltr_pM2l R c c0) scale_u mulrCA.
      apply: lt_le_trans (lt_le_trans p_small p0_mass) _.
      exact: (@ler_wpM2l R delta1 (ltW delta10) _ _ h_scaled).
    have inside : K y u `<=` U F rho.
      move=> z near; exists x=> //.
      have u_half : u < rho/2.
        rewrite -(@ltr_pM2l R c c0) scale_u mulrA c_rho mul1r.
        by move: p_half; rewrite div1r.
      have triangle := metric_triangle x y z.
      change (is_true (mdist y z <= u)) in near.
      have t_half : t/2 <= rho/2 by rewrite ler_pM2r ?invr_gt0 ?ltr0n // /rho lerDr.
      have distance_bound := ler_ltD (le_trans x_half t_half) (le_lt_trans near u_half).
      by move: (le_lt_trans triangle distance_bound); rewrite -splitr.
    have transformed := local_mass u (ltac:(by rewrite scale_u)).
    change (varifold_weight V' (K y' (c*u)) =
      ((c^+k.+1)%:E*varifold_weight A (K y u))%E) in transformed.
    rewrite scale_u in transformed.
    rewrite transformed (weight_A _ inside) -scale_u scaled_coefficient.
    apply: lee_wpmul2l; first exact: ltW power_pos.
    exact: (mass_near u (andb_true_intro (conj u0 u_small))).
  have [z Fz slope_ok] := point_limit _ _ _ _ _ _ data_point cone_upper closest
    (fun z Fz => le_trans h_scaled (slope_failed z Fz).1) mass'.
  by move: (slope_failed z Fz).2; rewrite ltNge slope_ok.
Qed.

End MultilayerHeightBoundedRatios.
