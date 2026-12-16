(** Menne (2010), Lemma 3.12, pp. 386–389. The fixed positive
    radius ratios are handled by the stationary contradiction.
    At smaller ratios, iterate the closed-ball estimate and use the
    smaller radius with zero offset. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions cardinality reals ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm Hom
  MetricClosedBalls CoveringFamilyUP EuclideanBallVolume MetricSetDistanceUP FiniteRealMaximum MeasureBasic.
From Allard Require Import AllardGrassmann AllardLocalVarifolds AllardLocalWeightRegularity.
From Menne2010 Require Import MultilayerStatements MultilayerHeightCentres MultilayerHeightBoundedRatios
  MultilayerHeightRadiusIteration MultilayerHeightMassIteration ApproximationPreliminaries MultilayerVariableOffset.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerHeightEstimate.
Variables (R : realType) (k l : nat).
Local Notation n := (k.+1+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation B y r := (@metric_open_ball R X y r).
Local Notation K y r := (@metric_closed_ball R X y r).
Local Notation U F r := (\bigcup_(x in [set` F]) B x r).
Local Notation W F r := (\bigcup_(x in [set` F]) K x r).
Local Notation P T := (set_val T : Hom E E).
Local Notation C F z T s t := (\bigcup_(x in [set` F]) @menne_cone_part R k.+1 l T s x (x+z) t).
Local Notation omega := (euclidean_unit_ball_volume R k.+1).

Lemma menne_3_12_finite_nearest (F : {fset X}) (dist : X -> R) (y : X) :
  F != fset0 -> is_metric_set_distance [set` F] dist ->
  exists x, x \in F /\ mdist x y = dist y.
Proof.
move=> /fset0Pn [a Fa] distance.
have [x [Fx smallest]] := @finite_nonempty_real_maximum R X [set` F] (fun z => -mdist y z)
  (finite_fset F) (ex_intro _ a Fa).
exists x; split=> //; rewrite metric_sym.
apply/le_anti/andP; split.
- apply: (metric_set_distance_greatest distance)=> z Fz.
  by move: (smallest z Fz); rewrite lerN2.
- exact: (@metric_set_distance_lower R X _ dist distance y x Fx).
Qed.

End MultilayerHeightEstimate.

Theorem menne_3_12 (R : realType) : @menne_3_12_statement R.
Proof.
move=> l [//|k] Q delta1 delta2 s s0 M lambda l0 _ Q0 /andP[d10 d11] /andP[d20 d21]
  s_range /andP[s00 s01] M0 lambda_condition.
have [/andP[lambda0 lambda1] _] := lambda_condition.
pose M' := M+1.
have M'0 : 0 < M' by rewrite /M'; exact: ltr_wpDl M0 ltr01.
have MM' : M <= M' by rewrite /M' lerDl ler01.
pose a1 := Num.min delta1 (1/2).
pose a2 := Num.min delta2 (1/2).
have half0 : 0 < (1/2:R) by rewrite divr_gt0 ?ltr0n.
have a10 : 0 < a1 by rewrite /a1 lt_min d10 half0.
have a20 : 0 < a2 by rewrite /a2 lt_min d20 half0.
have a1half : a1 <= 1/2 by rewrite /a1 ge_min lexx orbT.
have a2half : a2 <= 1/2 by rewrite /a2 ge_min lexx orbT.
have a1_delta : a1 <= delta1 by rewrite /a1 ge_min lexx.
have a2_delta : a2 <= delta2 by rewrite /a2 ge_min lexx.
have a11 : a1 < 1 by lra.
have a21 : a2 <= 1 by lra.
have a_sum : a1+a2 <= 1 by lra.
pose s1 := (s0+1)/2.
have doubled_s : s1+s1 = s0+1 by rewrite /s1 -splitr.
have s10 : 0 < s1 by lra.
have s11 : s1 < 1 by lra.
have s01' : s0 <= s1 by lra.
have [lambda' lambda'_condition] := @menne_3_12_lambda_exists R k.+1 a2 s1 (ltn0Sn k)
  (andb_true_intro (conj a20 a21)) (andb_true_intro (conj s10 s11)).
have [lambda'_range _] := lambda'_condition.
have [lambda'0 lambda'1] := andP lambda'_range.
pose b := lambda'^+2/2.
have b0 : 0 < b by rewrite /b divr_gt0 ?exprn_gt0 ?ltr0n.
have b_square : b <= lambda'^+2.
  have square0 := sqr_ge0 lambda'.
  by rewrite /b ler_pdivrMr ?ltr0n // mulr_natr mulr2n lerDl.
have lambda'_square : lambda'^+2 <= lambda'.
  by rewrite expr2 -{3}(mulr1 lambda') ler_pM2l ?ltW.
have [e0 [e0_pos original]] := @menne_3_12_height_bounded_ratios R k l Q M' a1 delta2 s s0 lambda b
  l0 Q0 M'0 (andb_true_intro (conj a10 a11)) (andb_true_intro (conj d20 d21))
  (andb_true_intro (conj s00 s01)) s_range lambda_condition b0.
have [e1 [e1_pos reduced]] := @menne_3_12_height_bounded_ratios R k l Q M' a1 a2 s s1 lambda' b
  l0 Q0 M'0 (andb_true_intro (conj a10 a11)) (andb_true_intro (conj a20 a21))
  (andb_true_intro (conj (ltW s10) s11)) s_range lambda'_condition b0.
pose epsilon := Num.min e0 e1.
have epsilon0 : 0 < epsilon by rewrite /epsilon lt_min e0_pos e1_pos.
exists epsilon; split=> // Xs T d r t zeta V O mu variation tilt project nonempty same zeta_length zeta_tangent
  d0 r0 t0 dt_M dt_r integral_V bounded_V densities sum_density mass small cone_upper.
pose n := (k.+1+l)%N.
pose X := inner_metric_space (@euclidean_inner_productP R n).
pose N := inner_norm (@euclidean_inner_productP R n).
pose omega := euclidean_unit_ball_volume R k.+1.
have omega0 := (@euclidean_unit_ball_volumeE R k.+1).2.
have measure_mu := allard_local_weight_is_measure integral_V.1.
have [F [same_F nonempty_F card_F _ sum_lower]] := @menne_3_12_integral_density_centres R X k.+1 Q mu Xs
  measure_mu nonempty densities sum_density.
have F_Xs x : x \in F -> Xs x by rewrite same_F.
have O_r : (\bigcup_(x in [set` F]) metric_open_ball x r) `<=` O by rewrite /O -same_F.
have flat x y : x \in F -> y \in F -> project (y-x) = 0.
  by move=> Fx Fy; rewrite /project -(hom_as_linearE (set_val T)) linearB !hom_as_linearE
    (same x y (F_Xs x Fx) (F_Xs y Fy)) subrr.
have dM' := le_trans dt_M (@ler_wpM2r R t (ltW t0) _ _ MM').
have t_r : t <= r by apply: le_trans _ dt_r; rewrite lerDr.
have mass' x : x \in F -> (mu (metric_open_ball x r) <= (M'*omega*r^+k.+1)%:E)%E.
  move=> Fx; apply: le_trans (mass x (F_Xs x Fx)) _.
  rewrite lee_fin -!mulrA; exact: (@ler_wpM2r R _ (mulr_ge0 (ltW omega0) (exprn_ge0 _ (ltW r0))) _ _ MM').
have small_at e : epsilon <= e -> forall x p, x \in F -> 0 < p < r -> menne_good_ball mu variation tilt e x p.
  by move=> le_e x p Fx pr; exact: (menne_good_ball_weaken measure_mu le_e (small x p (F_Xs x Fx) pr)).
have e0_le : epsilon <= e0 by rewrite /epsilon ge_min lexx.
have e1_le : epsilon <= e1 by rewrite /epsilon ge_min lexx orbT.
pose cones z aperture u := (\bigcup_(x in [set` F]) @menne_cone_part R k.+1 l T aperture x (x+z) u).
have original_cones : (mu (cones zeta s0 t) <= ((Q%:R+1-delta2)*omega*t^+k.+1)%:E)%E.
  by rewrite /cones -same_F.
have [mass_bound point_bound] := @original O V F T d t r zeta nonempty_F card_F O_r d0 t0 dM' dt_r
  integral_V bounded_V flat zeta_length zeta_tangent sum_lower mass' (small_at _ e0_le) original_cones.
pose bounded u := (mu (\bigcup_(x in [set` F]) metric_closed_ball x u) <= ((Q%:R+a1)*omega*u^+k.+1)%:E)%E.
pose admissible u := exists (d' : R) (z : R_n R n),
  [ /\ 0 <= d', d' <= M'*u, d'+u <= r, (N z <= d' /\ project z = z) &
    (mu (cones z s1 u) <= ((Q%:R+1-a2)*omega*u^+k.+1)%:E)%E ].
have initial : admissible t.
  exists d, zeta; split=> //.
  apply: le_trans _ (le_trans original_cones _).
  - apply: (measure_mono measure_mu)=> y [x Fx [close cone]]; exists x=> //; split; first exact: close.
    apply: le_lt_trans _ cone.
    exact: (@ler_wpM2r R _ (inner_norm_nonnegative (@euclidean_inner_productP R n) (y-x)) _ _ s01').
  - rewrite lee_fin -!mulrA; apply: (@ler_wpM2r R _ (mulr_ge0 (ltW omega0) (exprn_ge0 _ (ltW t0)))).
    by rewrite lerD2l lerN2.
have iterate_step u tau : 0 < u <= t -> admissible u -> lambda'^+2*u <= tau <= lambda'*u -> bounded tau.
  move=> /andP[u0 _] [d' [z [d'0 d'M d'u [z_bound z_plane] cone_u]]] /andP[tau_low tau_high].
  have [at_radius _] := @reduced O V F T d' u r z nonempty_F card_F O_r d'0 u0 d'M d'u integral_V bounded_V flat
    z_bound z_plane sum_lower mass' (small_at _ e1_le) cone_u.
  apply: (at_radius tau); apply/andP; split=> //.
  exact: le_trans (@ler_wpM2r R u (ltW u0) _ _ b_square) tau_low.
have restart u : 0 < u <= lambda'*t -> bounded u -> admissible u.
  move=> /andP[u0 ut] bounded_u.
  have lambda'_t : lambda'*t <= t by rewrite -{2}(mul1r t) ler_pM2r ?ltW.
  have ur : u <= r := le_trans ut (le_trans lambda'_t t_r).
  exists 0, 0; split; first exact: lexx.
  - exact: mulr_ge0 (ltW M'0) (ltW u0).
  - by rewrite add0r.
  - split; first by rewrite /N inner_norm0.
    by rewrite /project -hom_as_linearE linear0.
  - have bound := @menne_3_12_zero_offset_cone_bound R k.+1 l Q a1 a2 s1 u T [set` F] mu
      measure_mu u0 a_sum bounded_u.
    have same_cones : cones 0 s1 u = (\bigcup_(x in [set` F]) @menne_cone_part R k.+1 l T s1 x x u).
      by apply/seteqP; split=> y [x Fx inside]; exists x=> //; rewrite addr0 // in inside *.
    by rewrite same_cones.
have reduced_mass tau : 0 < tau <= lambda'*t -> bounded tau.
  exact: (@menne_3_12_iterate_height_mass R lambda' t admissible bounded lambda'_range t0 initial iterate_step restart tau).
split.
- move=> tau /andP[tau0 tau_le].
  have at_tau : bounded tau.
    case: (leP (b*t) tau)=> ratio.
    - exact: (mass_bound tau (andb_true_intro (conj ratio tau_le))).
    - apply: reduced_mass; apply/andP; split=> //.
      have comparison : b <= lambda' := le_trans b_square lambda'_square.
      exact: le_trans (ltW ratio) (@ler_wpM2r R t (ltW t0) _ _ comparison).
  rewrite same_F; apply: le_trans at_tau _.
  rewrite lee_fin -!mulrA; apply: (@ler_wpM2r R _ (mulr_ge0 (ltW omega0) (exprn_ge0 _ (ltW tau0)))).
  by rewrite lerD2l.
- move=> y dist distance near mass_y.
  have distance_F : is_metric_set_distance [set` F] dist by rewrite -same_F.
  have [x [Fx nearest]] := @menne_3_12_finite_nearest R k l F dist y nonempty_F distance_F.
  pose h := dist y.
  have h_nonneg : 0 <= h by rewrite /h -nearest mdist_ge0.
  case: (eqVneq h 0)=> [zero | positive].
  - have eq_dist : mdist x y = 0 by rewrite nearest -/h zero.
    have same_xy : y = x.
      apply/eqP; move: eq_dist; rewrite metric_sym inner_metric_distanceE=> /eqP.
      by rewrite inner_norm_eq0 subr_eq0.
    exists x; first exact: F_Xs x Fx.
    by rewrite same_xy subrr /N inner_norm0 mulr0 /project -hom_as_linearE linear0 inner_norm0.
  have h0 : 0 < h by rewrite lt_neqAle eq_sym positive h_nonneg.
  have all_far z : z \in F -> h <= mdist z y.
    by move=> Fz; rewrite metric_sym; exact: (@metric_set_distance_lower R X _ dist distance_F y z Fz).
  have enough_mass p : 0 < p < a1*h -> ((a1*omega * p^+k.+1)%:E <= mu (metric_closed_ball y p))%E.
    move=> /andP[p_positive p_small].
    have p_delta := lt_le_trans p_small (@ler_wpM2r R h h_nonneg _ _ a1_delta).
    apply: le_trans _ (mass_y p (andb_true_intro (conj p_positive p_delta))).
    rewrite lee_fin -!mulrA.
    exact: (@ler_wpM2r R _ (mulr_ge0 (ltW omega0) (exprn_ge0 _ (ltW p_positive))) _ _ a1_delta).
  have [z Fz slope] : exists2 z, z \in F & s*N (y-z) <= N (project (y-z)).
    case: (leP (b*t) h)=> ratio.
    - apply: (point_bound y h ratio _ all_far enough_mass).
      by exists x; split=> //; rewrite nearest.
    - have near_reduced : h <= lambda'*t/2.
        apply: le_trans (ltW ratio) _.
        rewrite /b mulrAC.
        have half_nonneg : 0 <= (2:R)^-1 by rewrite invr_ge0 ler0n.
        apply: (@ler_wpM2r R _ half_nonneg).
        exact: (@ler_wpM2r R _ (ltW t0) _ _ lambda'_square).
      have [j /andP[lo hi]] := @menne_3_12_distance_radius R lambda' t h lambda'_range t0
        (andb_true_intro (conj h0 near_reduced)).
      pose u := lambda'^+j*t.
      have u0 : 0 < u by rewrite /u mulr_gt0 ?exprn_gt0.
      have bu : b*u <= h by rewrite /b mulrAC; exact: lo.
      have admissible_geometric j0 : admissible (lambda'^+j0*t).
        case: j0=> [|j0]; first by rewrite expr0 mul1r.
        have u_upper : lambda'^+j0.+1*t <= lambda'*t.
          rewrite exprS -mulrA ler_pM2l // -{2}(mul1r t) ler_pM2r //.
          by rewrite exprn_ile1 ?ltW.
        have radius_range : 0 < lambda'^+j0.+1*t <= lambda'*t by rewrite mulr_gt0 ?exprn_gt0 // u_upper.
        exact: (restart (lambda'^+j0.+1*t) radius_range (reduced_mass _ radius_range)).
      have [d' [w [d'0 d'M d'u [w_bound w_plane] cone_u]]] := admissible_geometric j.
      have [_ at_point] := @reduced O V F T d' u r w nonempty_F card_F O_r d'0 u0 d'M d'u integral_V bounded_V flat
        w_bound w_plane sum_lower mass' (small_at _ e1_le) cone_u.
      apply: (at_point y h bu _ all_far enough_mass).
      by exists x; split=> //; rewrite nearest.
  by exists z; [exact: F_Xs z Fz | exact: slope].
Qed.
