(** Menne (2010), Lemma 3.11, pp. 384–386. Keep finitely many
    supported centres, shorten the outer radius, rescale, and
    translate the components. Use the orthogonal alignment to
    apply the fixed-plane contradiction to the resulting data. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerProductUP
  Hom FiniteCoordinates OrthonormalFamilies EuclideanStiefelInnerSplitting MetricSubsetBackground
  MetricClosedBalls CoveringFamilyUP EuclideanBallVolume MetricDensities MeasureSupport MeasureUP MeasureBasic
  NonnegativeSum RealPower ExtendedPositivePower.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardVarifolds AllardRectifiableSeries
  AllardLocalVarifolds AllardLocalWeightRegularity AllardLocalFirstVariation AllardFirstVariationFunctional
  AllardCompactnessStatement AllardLocalVarifoldSimilarity AllardLocalVarifoldOpenRestriction AllardVarifoldBlowup.
From Menne2010 Require Import MultilayerStatements MultilayerHomothety MultilayerOffsetRadiusReduction
  MultilayerCounterexampleRestriction MultilayerOffsetFiniteCentres MultilayerOffsetRestriction MultilayerNormaliseOffsetCounterexample
  MultilayerRelocateOffsetCounterexample MultilayerUniformOffsetSmallness MultilayerPlaneAlignment
  MultilayerAlignOffsetCounterexample.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerVariableOffset.
Variables (R : realType) (k l : nat).
Local Notation n := (k.+1+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation G := (projection_grassmann R n k.+1).
Local Notation pi := (@grassmann_bundle_point R n k.+1).
Local Notation Vdom W := (@metric_subset R GB (pi @^-1` W)).
Local Notation P T := (set_val T : Hom E E).
Local Notation B x r := (@metric_open_ball R X x r).
Local Notation U S r := (\bigcup_(x in S) B x r).
Local Notation W S f T s t := (\bigcup_(x in S) @menne_cone_part R k.+1 l T s x (f x) t).
Local Notation omega := (euclidean_unit_ball_volume R k.+1).
Local Notation power := (1-k.+1%:R^-1).

Lemma menne_good_ball_weaken (mu variation tilt : set X -> \bar R) (e e' : R) x p :
  is_measure mu -> e <= e' ->
  @menne_good_ball R k.+1 l mu variation tilt e x p -> @menne_good_ball R k.+1 l mu variation tilt e' x p.
Proof.
move=> measure_mu weaker [variation_small tilt_small].
have weaker_e : (e%:E <= e'%:E)%E by rewrite lee_fin.
split.
- apply: le_trans variation_small _.
  exact: (lee_wpmul2r (extended_positive_power_nonnegative _ _) weaker_e).
- apply: le_trans tilt_small _.
  exact: (lee_wpmul2r (measure_nonnegative measure_mu _) weaker_e).
Qed.

Lemma menne_3_11_reference_plane : inhabited G.
Proof.
pose embed := @widen_ord k.+1 n (leq_addr l k.+1).
pose basis (i : 'I_k.+1) := @coordinate_basis R n (embed i).
have injective_embed : injective embed.
  by move=> i j equal; apply: val_inj; exact: (congr1 val equal).
have orthonormal : orthonormal_family (@euclidean_inner_product R n) basis.
  move=> i j; rewrite /basis (@euclidean_coordinate_orthonormal_family R n).
  by rewrite (inj_eq injective_embed).
have projector := @frame_projector_orthogonal_projector R E (@euclidean_inner_product R n) IP n
  (@coordinate_basis R n) (@coordinate_basisP R n) k.+1 basis orthonormal.
exact: (inhabits (projection_grassmann_of projector)).
Qed.

Theorem menne_3_11_positive_parameters (Q : nat) (M delta s : R) :
  (0 < l)%N -> (0 < Q)%N -> 1 <= M -> 0 < delta <= 1/2 -> 0 < s < 1 ->
  exists epsilon : R, 0 < epsilon /\
  forall (Xs : set X) (T : G) (d r t : R) (f : X -> X) (V : set (Vdom (U Xs r)) -> \bar R),
    let mu := local_varifold_weight V in
    let variation := @allard_local_total_first_variation R n k.+1 (U Xs r) V in
    (forall x y, Xs x -> Xs y -> N (P T (y-x)) <= s*N (y-x)) ->
    (forall x y, Xs x -> Xs y -> N (P T (f y-f x)) <= s*N (f y-f x)) ->
    (forall x, Xs x -> N (f x-x) <= d /\ P T (f x-x) = f x-x) ->
    0 <= d -> 0 < r -> 0 < t -> d <= M*t -> d+t <= r ->
    is_local_integral_varifold V -> menne_locally_bounded_variation V ->
    ((Q%:R-1+delta)%:E <= nonnegative_sum Xs (lower_metric_density k.+1 mu))%E ->
    (forall x, Xs x -> measure_support mu x -> (mu (B x r) <= (M*omega*r^+k.+1)%:E)%E) ->
    (forall x p, Xs x -> measure_support mu x -> 0 < p < r ->
      menne_good_ball mu variation (menne_local_tilt T V) epsilon x p) ->
    (((Q%:R-delta)*omega*t^+k.+1)%:E <= mu (W Xs f T s t))%E.
Proof.
move=> l0 Q0 M1 /andP[delta0 delta_half] /andP[s0 s1].
have M0 : 0 <= M := le_trans ler01 M1.
have q0 : 0 < (Q%:R:R) by rewrite ltr0n.
have q1 : 1 <= (Q%:R:R) by rewrite ler1n.
have omega0 := (@euclidean_unit_ball_volumeE R k.+1).2.
have delta2 : delta/2+delta/2 = delta by rewrite -splitr.
have half_positive : 0 < delta/2 := divr_gt0 delta0 (ltr0n R 2).
have half_le_one : delta/2 <= 1 by lra.
have delta_less : delta < 1 by lra.
pose b : R := (4*Q%:R)^-1.
pose h : R := 1-b.
pose c : R := Q%:R-1+delta/2.
pose cap : R := Q%:R-delta.
have c0 : 0 <= c by rewrite /c; lra.
have b0 : 0 < b by rewrite /b invr_gt0 mulr_gt0 // ltr0n.
have bQ : b*Q%:R = 1/4 by rewrite /b invfM -mulrA (mulVf (lt0r_neq0 q0)) mulr1 mul1r.
have hQ : h*Q%:R = Q%:R-1/4 by rewrite /h mulrBl mul1r bQ !mul1r.
have enough : c < h*Q%:R by rewrite hQ /c; lra.
have strict_density : c < Q%:R-1+delta by rewrite /c; lra.
have [M' [MM' [M'_cap nonintegral]]] := @menne_3_11_nonintegral_mass_coefficient R M (lt_le_trans ltr01 M1).
have M'0 : 0 < M' := lt_le_trans (lt_le_trans ltr01 M1) MM'.
have [lambda [lambda_bounds lambda_mass]] := @menne_3_11_outer_radius_fraction R k.+1 (ltn0Sn k).
have [e_radius [e_radius0 reduce_radius]] := @menne_3_11_reduce_local_outer_radius R k l M M' lambda
  (andb_true_intro (conj M0 MM')) M'_cap M'0 nonintegral lambda_bounds lambda_mass.
have [e_density [e_density0 support_density]] := @menne_3_11_local_support_density R k l b b0.
have [e_mono [e_mono0 restrict_centres]] := @menne_3_11_restrict_to_selected_balls R k l Q (delta/2) s l0 Q0
  (andb_true_intro (conj half_positive half_le_one)) (andb_true_intro (conj (ltW s0) s1)).
pose Mass : R := Q%:R*(2*M).
pose D : R := 2*Q%:R+1.
pose L : R := D+(2+2*D+2*D/s)*Q%:R.
have D0 : 0 <= D by rewrite /D addr_ge0 ?mulr_ge0 ?ler0n.
have L0 : 0 <= L.
  have twice0 := mulr_ge0 (ler0n R 2) D0.
  exact: (addr_ge0 D0 (mulr_ge0 (addr_ge0 (addr_ge0 (ler0n R 2) twice0) (divr_ge0 twice0 (ltW s0))) (ltW q0))).
have Mass0 : 0 <= Mass := mulr_ge0 (ltW q0) (mulr_ge0 (ler0n R 2) M0).
have volume0 := mulr_ge0 Mass0 (ltW omega0).
have t_bound_pos : 0 < (1+Mass)^-1 by rewrite invr_gt0; exact: ltr_wpDr Mass0 ltr01.
have [T0] := menne_3_11_reference_plane.
have [e_limit [e_limit0 normalised]] := @menne_3_11_uniform_normalised_offset R k l T0 Q delta s
  ((1+Mass)^-1) (Mass*omega) L (andb_true_intro (conj delta0 delta_less))
  (andb_true_intro (conj (ltW s0) s1)) t_bound_pos volume0 L0.
pose C := real_power (Mass*omega) power.
have C0 : 0 <= C := real_power_nonnegative _ _.
pose factor : R := 1+Q%:R*C+Q%:R*Q%:R*(Mass*omega).
have variation_factor0 := mulr_ge0 (ltW q0) C0.
have tilt_factor0 := mulr_ge0 (mulr_ge0 (ltW q0) (ltW q0)) volume0.
have factor0 : 0 < factor by rewrite /factor; lra.
pose e := Num.min e_radius (Num.min e_density (Num.min e_mono (e_limit/factor))).
have e0 : 0 < e by rewrite /e !lt_min e_radius0 e_density0 e_mono0 (divr_gt0 e_limit0 factor0).
have e_radius_le : e <= e_radius by rewrite /e ge_min lexx.
have e_density_le : e <= e_density by rewrite /e !ge_min lexx !orbT.
have e_mono_le : e <= e_mono by rewrite /e !ge_min lexx !orbT.
have e_limit_le : e <= e_limit/factor by rewrite /e !ge_min lexx !orbT.
have small_variation : Q%:R*(e*C) <= e_limit.
  have scaled : e*factor <= e_limit by move: e_limit_le; rewrite ler_pdivlMr.
  rewrite mulrCA; apply: le_trans _ scaled.
  apply: (@ler_wpM2l R e (ltW e0)).
  by rewrite /factor; lra.
have small_tilt : Q%:R*(Q%:R*(e*(Mass*omega))) <= e_limit.
  have scaled : e*factor <= e_limit by move: e_limit_le; rewrite ler_pdivlMr.
  have regroup : Q%:R*(Q%:R*(e*(Mass*omega))) = e*(Q%:R*Q%:R*(Mass*omega)) by ring.
  rewrite regroup; apply: le_trans _ scaled.
  apply: (@ler_wpM2l R e (ltW e0)).
  by rewrite /factor; lra.
exists e; split=> // Xs T d r t f V mu variation slopes slopes_f shifts d0 r0 t0 dtM dt_r
  integral_V bounded_V density_sum mass small.
pose rho := d+t.
have rho0 : 0 < rho := ltr_wpDl d0 t0.
have measure_mu := allard_local_weight_is_measure integral_V.1.
have in_U x : Xs x -> B x r `<=` U Xs r by move=> Xx y close; exists x.
have density_at x : Xs x -> measure_support mu x -> (h%:E <= lower_metric_density k.+1 mu x)%E.
  move=> Xx supported.
  apply: (@support_density (U Xs r) V T x r integral_V r0 (in_U x Xx) (le_lt_trans (mass x Xx supported) (ltry _)) supported).
  by move=> p pr; exact: (menne_good_ball_weaken measure_mu e_density_le (small x p Xx supported pr)).
have strict_sum : (c%:E < nonnegative_sum Xs (lower_metric_density k.+1 mu))%E.
  by apply: lt_le_trans _ density_sum; rewrite lte_fin.
have [F [nonempty card_F selected lower_sum]] := @menne_3_11_finite_supported_centres R k l mu Xs Q c h
  measure_mu c0 enough density_at strict_sum.
have cap_rho x : x \in F -> (mu (B x rho) <= (2*M*omega*rho^+k.+1)%:E)%E.
  move=> Fx; have [Xx supported] := selected x Fx.
  apply: (@reduce_radius (U Xs r) V T x r d t (in_U x Xx) d0 t0 dt_r integral_V bounded_V (mass x Xx supported)).
  by move=> p pr; exact: (menne_good_ball_weaken measure_mu e_radius_le (small x p Xx supported pr)).
pose O := U [set` F] rho.
have O_U : O `<=` U Xs r.
  by move=> y [x Fx close]; exists x; [exact: (selected x Fx).1 | exact: lt_le_trans close dt_r].
have good x p : x \in F -> 0 < p < rho -> menne_good_ball mu variation (menne_local_tilt T V) e x p.
  move=> Fx /andP[p0 p_rho].
  exact: (small x p (selected x Fx).1 (selected x Fx).2 (andb_true_intro (conj p0 (lt_le_trans p_rho dt_r)))).
pose A := @allard_local_to_ambient R n k.+1 O (@allard_local_open_restrict R n k.+1 (U Xs r) O V).
have [integral_A mass_A weight_A lower_A small_A] := @restrict_centres (U Xs r) V F T rho (2*M)
  card_F O_U rho0 (mulr_ge0 (ler0n R 2) M0) integral_V bounded_V
  (fun x y Fx Fy => slopes x y (selected x Fx).1 (selected y Fy).1) (ltW lower_sum) cap_rho
  (fun x p Fx pr => menne_good_ball_weaken measure_mu e_mono_le (good x p Fx pr)).
have finite_O : (mu O < +oo)%E.
  apply: le_lt_trans _ (ltry (Mass*omega*rho^+k.+1)).
  rewrite /mu.
  rewrite -(@menne_3_6_restricted_counterexample_total R k.+1 l O (U Xs r) V).
  exact: mass_A.
have exact_small_A x p : x \in F -> 0 < p < rho ->
    menne_good_ball (varifold_weight A) (total_first_variation A) (menne_tilt_measure T A) e x p.
  move=> Fx pr.
  have ball_O : B x rho `<=` O by move=> y near; exists x.
  exact: (@menne_3_6_restricted_counterexample_good_ball R k.+1 l O (U Xs r) V O_U
    (ltac:(by apply: bigcup_open=> z _; exact: metric_open_ball_open)) integral_V finite_O T x p rho e pr ball_O (good x p Fx pr)).
have ball_lower p : 0 < p <= rho -> ((cap*omega * p^+k.+1)%:E <= varifold_weight A (U [set` F] p))%E.
  move=> pr; apply: le_trans _ (lower_A p pr).
  rewrite lee_fin -!mulrA.
  apply: (@ler_wpM2r R _ (mulr_ge0 (ltW omega0) (exprn_ge0 _ (ltW (andP pr).1)))).
  by rewrite /cap; lra.
rewrite leNgt; apply/negP=> smaller.
have cone_inside : W [set` F] f T s t `<=` O.
  move=> y [x Fx [near _]]; exists x=> //.
  have displacement : mdist x (f x) <= d by rewrite metric_sym inner_metric_distanceE; exact: (shifts x (selected x Fx).1).1.
  exact: le_lt_trans (metric_triangle x (f x) y) (ler_ltD displacement near).
have upper_A : (varifold_weight A (W [set` F] f T s t) <= (cap*omega*t^+k.+1)%:E)%E.
  rewrite weight_A //; apply: le_trans _ (ltW smaller).
  apply: (measure_mono measure_mu)=> y [x Fx close]; by exists x; [exact: (selected x Fx).1 | exact: close].
pose scale := rho^-1.
pose g := @allard_similarity R n scale 0.
pose gi := @allard_similarity_inverse R n scale 0.
pose F' := @menne_rescale_centres R n rho F.
pose f' (x : X) := g (f (gi x)).
pose A' := @varifold_blowup R n k.+1 A 0 scale.
have dt_mass : d <= Mass*t.
  apply: le_trans dtM _; apply: (@ler_wpM2r R t (ltW t0)).
  have M_twice : M <= 2*M by lra.
  have twice_M0 : 0 <= 2*M := mulr_ge0 (ler0n R 2) M0.
  apply: le_trans M_twice _.
  by move: (@ler_wpM2r R _ twice_M0 _ _ q1); rewrite mul1r.
have [[card' [integral_A' mass_A']] [d'_0 [t'_lower radii]] [slope' slope_f' shift'] lower' [small' upper']] :=
  @menne_3_11_rescale_offset_counterexample R k l F T A f Mass cap s e rho d t Mass0 (ltW e0) d0 t0 dt_mass erefl
    integral_A mass_A (fun x y Fx Fy => slopes x y (selected x Fx).1 (selected y Fy).1)
    (fun x y Fx Fy => slopes_f x y (selected x Fx).1 (selected y Fy).1)
    (fun x Fx => shifts x (selected x Fx).1) ball_lower exact_small_A upper_A.
have nonempty' : F' != fset0 by rewrite -cardfs_eq0 card' cardfs_eq0.
have card_F' : (#|`F'| <= Q)%N by rewrite card'.
have scale0 : 0 < scale by rewrite /scale invr_gt0.
have scaled_t0 := mulr_gt0 scale0 t0.
have codimension : (k.+1 < n)%N by rewrite -{1}(addn0 k.+1) ltn_add2l.
have [F'' [f'' [A'' [[nonempty'' [card'' bounded]] [slope'' slope_f'' shift''] [integral_A'' total_A'']
    [agreement cone_agreement] [var'' tilt'']]]]] :=
  @menne_3_11_relocate_offset_counterexample R k.+1 l F' T A' f' Q s (scale*d) (scale*t) (e*C) (e*(Mass*omega))
    codimension s0 scaled_t0 (ltac:(by rewrite radii)) nonempty' card_F' integral_A' (le_lt_trans mass_A' (ltry _))
    (mulr_ge0 (ltW e0) C0) (mulr_ge0 (ltW e0) volume0) slope' slope_f' shift'
    (fun x Fx => (small' x Fx).1) (fun x Fx => (small' x Fx).2).
have data : @menne_3_11_normalised_data R k l T Q delta s ((1+Mass)^-1) (Mass*omega) L e_limit F'' f'' A'' (scale*d) (scale*t).
  constructor.
  - apply/andP; split; first exact: t'_lower.
    by rewrite -radii lerDr.
  - exact: radii.
  - exact: nonempty''.
  - by rewrite card''.
  - exact: bounded.
  - exact: slope''.
  - exact: slope_f''.
  - exact: shift''.
  - exact: integral_A''.
  - rewrite total_A'' varifold_weightE; apply: le_trans _ mass_A'.
    exact: (measure_mono (varifold_measure integral_A'.1) (subsetT _)).
  - by move=> p pr; rewrite (agreement p (andP pr).2); exact: (lower' p pr).
  - by apply: le_trans var'' _; rewrite lee_fin.
  - by move=> test compact_test test_le; exact: le_trans (tilt'' test compact_test test_le) small_tilt.
have [u [orthogonal_u aligns]] := @menne_3_11_orthogonal_plane_alignment R n k.+1 T T0.
have [rotated exact_cones] := @menne_3_11_align_offset_counterexample R k l T T0 u orthogonal_u (fun x => esym (aligns x))
  Q delta s ((1+Mass)^-1) (Mass*omega) L e_limit F'' f'' A'' (scale*d) (scale*t) data.
have contradiction := normalised _ _ _ _ _ rotated.
rewrite exact_cones cone_agreement in contradiction.
by move: (lt_le_trans contradiction upper'); rewrite ltxx.
Qed.

End MultilayerVariableOffset.

(** Menne (2010), Lemma 3.11, pp. 384–386. *)
Theorem menne_3_11 (R : realType) : @menne_3_11_statement R.
Proof.
move=> l [//|k] Q M delta s l0 _ Q0 M0 delta0 /andP[s0 s1].
pose M' : R := M+1.
pose delta' := Num.min delta (1/2).
pose s' := (s+1)/2.
have M'1 : 1 <= M' by rewrite /M' lerDr.
have MM' : M <= M' by rewrite /M' lerDl ler01.
have half_positive : 0 < (1/2:R) by rewrite divr_gt0 ?ltr0n.
have delta'0 : 0 < delta' by rewrite /delta' lt_min delta0 half_positive.
have delta'_delta : delta' <= delta by rewrite /delta' ge_min lexx.
have delta'_half : delta' <= 1/2 by rewrite /delta' ge_min lexx orbT.
have s_sum : s'+s' = s+1 by rewrite /s' -splitr.
have ss' : s <= s' by lra.
have s'0 : 0 < s' by lra.
have s'1 : s' < 1 by lra.
have [epsilon [epsilon0 valid]] := @menne_3_11_positive_parameters R k l Q M' delta' s' l0 Q0 M'1
  (andb_true_intro (conj delta'0 delta'_half)) (andb_true_intro (conj s'0 s'1)).
exists epsilon; split=> // Xs T d r t f V domain mu variation tilt P slopes slopes_f shifts
  d0 r0 t0 dtM dt_r integral_V bounded_V density_sum mass small.
pose IP := @euclidean_inner_productP R (k.+1+l).
pose N := inner_norm IP.
have weaker x y : Xs x -> Xs y -> N (P (y-x)) <= s'*N (y-x).
  move=> Xx Xy; apply: le_trans (slopes x y Xx Xy) _.
  exact: (@ler_wpM2r R _ (inner_norm_nonnegative IP (y-x)) s s' ss').
have weaker_f x y : Xs x -> Xs y -> N (P (f y-f x)) <= s'*N (f y-f x).
  move=> Xx Xy; apply: le_trans (slopes_f x y Xx Xy) _.
  exact: (@ler_wpM2r R _ (inner_norm_nonnegative IP (f y-f x)) s s' ss').
have dtM' := le_trans dtM (@ler_wpM2r R t (ltW t0) _ _ MM').
have density_sum' : ((Q%:R-1+delta')%:E <= nonnegative_sum Xs (lower_metric_density k.+1 mu))%E.
  by apply: le_trans _ density_sum; rewrite lee_fin lerD2l.
have r_factor : 0 <= euclidean_unit_ball_volume R k.+1*r^+k.+1 :=
  mulr_ge0 (ltW (@euclidean_unit_ball_volumeE R k.+1).2) (exprn_ge0 _ (ltW r0)).
have mass' x : Xs x -> measure_support mu x ->
  (mu (metric_open_ball x r) <= (M'*euclidean_unit_ball_volume R k.+1*r^+k.+1)%:E)%E.
  move=> Xx supported; apply: le_trans (mass x Xx supported) _.
  rewrite lee_fin -!mulrA; exact: (@ler_wpM2r R _ r_factor _ _ MM').
have lower := valid Xs T d r t f V weaker weaker_f shifts d0 r0 t0 dtM' dt_r
  integral_V bounded_V density_sum' mass' small.
apply: le_trans _ (le_trans lower _).
- rewrite lee_fin -!mulrA.
  apply: (@ler_wpM2r R _ (mulr_ge0 (ltW (@euclidean_unit_ball_volumeE R k.+1).2) (exprn_ge0 _ (ltW t0)))).
  by lra.
- apply: (measure_mono (allard_local_weight_is_measure integral_V.1))=> y [x Xx [near cone_ineq]].
  exists x=> //; split; first exact: near.
  exact: (le_lt_trans (@ler_wpM2r R _ (inner_norm_nonnegative IP (y-x)) s s' ss') cone_ineq).
Qed.
