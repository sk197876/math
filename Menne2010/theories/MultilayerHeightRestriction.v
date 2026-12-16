(** Menne (2010), proof of Lemma 3.12(1)–(2), pp. 387–388.
    Reduce the outer radius by 3.9 and 3.10, restrict to the new
    open union, and use 3.6 at all the positive smaller radii. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm Hom
  MetricSubsetBackground MetricClosedBalls CoveringFamilyUP EuclideanBallVolume MetricDensities
  MeasureBasic NonnegativeSum.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries AllardLocalVarifolds
  AllardLocalVarifoldOpenRestriction AllardLocalWeightRegularity AllardLocalFirstVariation AllardFirstVariationFunctional
  AllardCompactnessStatement.
From Menne2010 Require Import MultilayerStatements MultilayerRadiusNormalisation MultilayerOffsetRadiusReduction
  MultilayerCounterexampleRestriction MultilayerOffsetRestriction MultilayerTiltMeasure MultilayerVariableOffset.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerHeightRestriction.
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
Local Notation B x r := (@metric_open_ball R X x r).
Local Notation U F r := (\bigcup_(x in [set` F]) B x r).
Local Notation P T := (set_val T : Hom E E).
Local Notation omega := (euclidean_unit_ball_volume R k.+1).

Theorem menne_3_12_restrict_height_data (Q : nat) (M delta e_target : R) :
  (0 < l)%N -> (0 < Q)%N -> 0 < M -> 0 < delta <= 1 -> 0 < e_target ->
  exists epsilon : R, 0 < epsilon /\
  forall (W : set X) (V : set (L W) -> \bar R) (F : {fset X}) (T : G) (d t r : R),
    let mu := local_varifold_weight V in
    let variation := allard_local_total_first_variation V in
    let rho := d+t in
    let O := U F rho in
    let A := @allard_local_to_ambient R n k.+1 O (@allard_local_open_restrict R n k.+1 W O V) in
    (#|`F| <= Q)%N -> U F r `<=` W -> 0 <= d -> 0 < t -> d+t <= r ->
    is_local_integral_varifold V -> menne_locally_bounded_variation V ->
    (forall x y, x \in F -> y \in F -> P T (y-x) = 0) ->
    nonnegative_sum [set` F] (lower_metric_density k.+1 mu) = (Q%:R)%:E ->
    (forall x, x \in F -> (mu (B x r) <= (M*omega*r^+k.+1)%:E)%E) ->
    (forall x p, x \in F -> 0 < p < r -> menne_good_ball mu variation (menne_local_tilt T V) epsilon x p) ->
    [ /\ is_integral_varifold A, (A setT <= (Q%:R*(2*M)*omega*rho^+k.+1)%:E)%E,
      (forall H, H `<=` O -> varifold_weight A H = mu H),
      (forall p, 0 < p <= rho -> (((Q%:R-delta)*omega * p^+k.+1)%:E <= varifold_weight A (U F p))%E) &
      forall x p, x \in F -> 0 < p < rho -> menne_good_ball (varifold_weight A) (total_first_variation A)
        (menne_tilt_measure T A) e_target x p ].
Proof.
move=> l0 Q0 M0 delta_range target0.
have [M' [MM' [M'_cap nonintegral]]] := @menne_3_11_nonintegral_mass_coefficient R M M0.
have [lambda [lambda_bounds lambda_mass]] := @menne_3_11_outer_radius_fraction R k.+1 (ltn0Sn k).
have [e_radius [e_radius0 reduce_radius]] := @menne_3_11_reduce_local_outer_radius R k l M M' lambda
  (andb_true_intro (conj (ltW M0) MM')) M'_cap (lt_le_trans M0 MM') nonintegral lambda_bounds lambda_mass.
have [e_lower [e_lower0 restrict_centres]] := @menne_3_11_restrict_to_selected_balls R k l Q delta 0 l0 Q0
  delta_range (andb_true_intro (conj (lexx (0:R)) ltr01)).
pose epsilon := Num.min e_target (Num.min e_radius e_lower).
have eps0 : 0 < epsilon by rewrite /epsilon !lt_min target0 e_radius0 e_lower0.
have eps_target : epsilon <= e_target by rewrite /epsilon ge_min lexx.
have eps_radius : epsilon <= e_radius by rewrite /epsilon !ge_min lexx orbT.
have eps_lower : epsilon <= e_lower by rewrite /epsilon !ge_min lexx !orbT.
exists epsilon; split=> // W V F T d t r mu variation rho O A card_F outer_W d0 t0 dt_r integral_V bounded_V
  flat density_sum mass small.
have measure_mu := allard_local_weight_is_measure integral_V.1.
have rho0 : 0 < rho := ltr_wpDl d0 t0.
have O_W : O `<=` W.
  move=> y [x Fx close]; apply: outer_W; exists x=> //.
  exact: lt_le_trans close dt_r.
have cap_rho x : x \in F -> (mu (B x rho) <= (2*M*omega*rho^+k.+1)%:E)%E.
  move=> Fx.
  have ball_W : B x r `<=` W by move=> y close; apply: outer_W; exists x.
  apply: (@reduce_radius W V T x r d t ball_W d0 t0 dt_r integral_V bounded_V (mass x Fx)).
  by move=> p pr; exact: (menne_good_ball_weaken measure_mu eps_radius (small x p Fx pr)).
have slopes x y : x \in F -> y \in F -> N (P T (y-x)) <= 0*N (y-x).
  by move=> Fx Fy; rewrite (flat x y Fx Fy) inner_norm0 mul0r.
have density_lower : ((Q%:R-1+delta)%:E <= nonnegative_sum [set` F] (lower_metric_density k.+1 mu))%E.
  by rewrite density_sum lee_fin; move: (andP delta_range).2; lra.
have good x p : x \in F -> 0 < p < rho -> menne_good_ball mu variation (menne_local_tilt T V) epsilon x p.
  by move=> Fx /andP[p0 p_rho]; exact: (small x p Fx (andb_true_intro (conj p0 (lt_le_trans p_rho dt_r)))).
have [integral_A mass_A weight_A lower_A _] := @restrict_centres W V F T rho (2*M) card_F O_W rho0
  (mulr_ge0 (ler0n R 2) (ltW M0)) integral_V bounded_V slopes density_lower cap_rho
  (fun x p Fx pr => menne_good_ball_weaken measure_mu eps_lower (good x p Fx pr)).
have finite_O : (mu O < +oo)%E.
  apply: le_lt_trans _ (ltry (Q%:R*(2*M)*omega*rho^+k.+1)).
  rewrite /mu -(@menne_3_6_restricted_counterexample_total R k.+1 l O W V).
  exact: mass_A.
split=> // x p Fx pr.
have ball_O : B x rho `<=` O by move=> y near; exists x.
exact: (@menne_3_6_restricted_counterexample_good_ball R k.+1 l O W V O_W
  (ltac:(by apply: bigcup_open=> z _; exact: metric_open_ball_open)) integral_V finite_O T x p rho e_target pr ball_O
  (menne_good_ball_weaken measure_mu eps_target (good x p Fx pr))).
Qed.

End MultilayerHeightRestriction.
