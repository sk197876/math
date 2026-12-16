(** Menne (2010), proof of Lemma 3.6, pp. 381–382. Reduce
    a failed mass comparison to at most Q centres and a first
    crossing radius, and normalise the restriction there. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MetricDensities MeasureSupport
  MeasureUP MeasureBasic RadonBorelRegularity BorelRegularMeasureUP TopologicalBorel
  EuclideanBallVolume RealPower ExtendedPositivePower NonnegativeSum NonnegativeSumSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardLocalVarifolds AllardLocalVarifoldOpenRestriction AllardCompactnessStatement
  AllardFirstVariationFunctional AllardLocalFirstVariation AllardVarifoldBlowup.
From Menne2010 Require Import MultilayerStatements MultilayerCounterexampleRestriction
  MultilayerCounterexampleRadius MultilayerHomothety MultilayerRescaledSmallness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FiniteNormalisation.
Variables (R : realType) (k l : nat).
Local Notation n := (k.+1+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation pi := (@grassmann_bundle_point R n k.+1).
Local Notation L W := (@metric_subset R GB (pi @^-1` W)).
Local Notation B a u := (@metric_open_ball R X a u).
Local Notation K a u := (@metric_closed_ball R X a u).
Local Notation U S u := (\bigcup_(x in S) B x u).
Local Notation omega := (euclidean_unit_ball_volume R k.+1).
Local Notation exponent := (1-k.+1%:R^-1).

Variables (Q : nat) (c d h s epsilon : R) (S : set X) (T : projection_grassmann R n k.+1).
Variables (r rho : R) (V : set (L (U S r)) -> \bar R).
Local Notation P := (set_val T : Hom E E).
Local Notation W := (U S r).
Local Notation mu := (@local_varifold_weight R n k.+1 W V).
Local Notation var_V := (@allard_local_total_first_variation R n k.+1 W V).
Local Notation tilt_V := (@menne_local_tilt R k.+1 l T W V).

Theorem menne_3_6_finite_normalisation :
  0 <= c -> c <= d -> d <= Q%:R -> 0 <= d*omega -> c < h*Q%:R -> 0 <= epsilon ->
  0 < rho <= r -> is_local_integral_varifold V ->
  (forall x y, S x -> S y -> N (P (y-x)) <= s*N (y-x)) ->
  (c%:E < nonnegative_sum S (lower_metric_density k.+1 mu))%E ->
  (forall x p, S x -> measure_support mu x -> 0 < p < r ->
    @menne_good_ball R k.+1 l mu var_V tilt_V epsilon x p) ->
  (forall (A : set GB -> \bar R) (x : X),
    let m := varifold_weight A in
    is_integral_varifold A -> (A setT < +oo)%E -> measure_support m x ->
    (forall p, 0 < p < rho -> (total_first_variation A (K x p) <=
      epsilon%:E * extended_positive_power (m (K x p)) exponent)%E) ->
    (h%:E <= lower_metric_density k.+1 m x)%E) ->
  (mu (U S rho) < (d*omega*rho^+k.+1)%:E)%E ->
  exists (F : {fset X}) (A : set GB -> \bar R),
    [ /\ F != fset0 /\ (#|`F| <= Q)%N,
      (forall x y, x \in F -> y \in F -> N (P (y-x)) <= s*N (y-x)),
      is_integral_varifold A /\ (A setT <= (d*omega)%:E)%E,
      (forall p, 0 < p <= 1 -> ((c * omega * p^+k.+1)%:E <= varifold_weight A (U [set` F] p))%E) &
      forall x, x \in F ->
        (total_first_variation A (B x 1) <= (epsilon*real_power (Q%:R*omega) exponent)%:E)%E /\
        (menne_tilt_measure T A (B x 1) <= (epsilon*(Q%:R*omega))%:E)%E ].
Proof.
move=> c0 cd dQ mass0 enough epsilon0 /andP[rho0 rho_r] integral_V slope density_sum small density_lower failure.
have open_union (S' : set X) u : open (U S' u) by apply: bigcup_open=> x _; exact: metric_open_ball_open.
have mono_union (S' : set X) a b : a <= b -> U S' a `<=` U S' b.
  by move=> ab y [x Sx close]; exists x=> //; exact: lt_le_trans close ab.
have ball_union x S' u : S' x -> B x u `<=` U S' u by move=> Sx y near; exists x.
pose O := U S rho.
pose A := @allard_local_to_ambient R n k.+1 O (@allard_local_open_restrict R n k.+1 W O V).
pose m := varifold_weight A.
have O_W : O `<=` W := mono_union S rho r rho_r.
have open_O := open_union S rho.
have finite_O : (mu O < +oo)%E := lt_trans failure (ltry _).
have integral_A := @menne_3_6_restricted_counterexample_integral R k.+1 l O W V O_W open_O integral_V finite_O.
have total_A : (A setT < +oo)%E.
  by rewrite /A (@menne_3_6_restricted_counterexample_total R k.+1 l O W V).
have weight_A H : m H = mu (H `&` O) := @menne_3_6_restricted_counterexample_weight R k.+1 l O W V H.
have centres_in_O x : S x -> O x by move=> Sx; exists x=> //; rewrite /metric_open_ball /mkset mdistxx.
have support_A x : S x -> measure_support m x <-> measure_support mu x.
  by move=> Sx; exact: (menne_3_6_restricted_counterexample_support open_O integral_V (centres_in_O x Sx)).
have density_A x : S x -> lower_metric_density k.+1 m x = lower_metric_density k.+1 mu x.
  move=> Sx.
  exact (@menne_3_6_restricted_counterexample_lower_density R k.+1 l O W V open_O x (centres_in_O x Sx)).
have lower x : S x -> measure_support m x -> (h%:E <= lower_metric_density k.+1 m x)%E.
  move=> Sx supported; apply: (density_lower A x integral_A total_A supported)=> p radius_bounds.
  have local_small := small x p Sx ((support_A x Sx).1 supported)
    (andb_true_intro (conj (andP radius_bounds).1 (lt_le_trans (andP radius_bounds).2 rho_r))).
  exact: (@menne_3_6_restricted_counterexample_good_ball R k.+1 l O W V O_W open_O integral_V finite_O
    T x p rho epsilon radius_bounds (ball_union x S rho Sx) local_small).1.
have [measure_m radon_m] := allard_3_1 integral_A.1.
have measured x u (_ : 0 < u) : measure_measurable m (K x u).
  apply: (@borel_regular_borel_measurable R X m measure_m (radon_borel_regular measure_m radon_m)).
  exact: (closed_borel_set (@metric_closed_ball_closed R X x u)).
have density_sum_A : (c%:E < nonnegative_sum S (lower_metric_density k.+1 m))%E.
  by rewrite (@nonnegative_sum_ext R X S _ _ density_A).
have failure_A : (m O < (d*omega*rho^+k.+1)%:E)%E by rewrite weight_A setIid.
have [F [t [centres card_F nonempty /andP[t0 t_rho] [upper earlier]]]] :=
  @menne_3_6_finite_counterexample_radius R X k.+1 m S Q c d h rho
    measure_m radon_m cd c0 enough rho0 measured lower density_sum_A failure_A.
pose O' := U [set` F] t.
have O'_O : O' `<=` O.
  by move=> y [x Fx close]; exists x; [exact: (centres x Fx).1 | exact: lt_trans close t_rho].
have O'_W := subset_trans O'_O O_W.
have open_O' := open_union [set` F] t.
have mass_O' : (mu O' <= (d*omega*t^+k.+1)%:E)%E by move: upper; rewrite weight_A (setIidl O'_O).
have finite_O' := le_lt_trans mass_O' (ltry _).
pose C := @allard_local_to_ambient R n k.+1 O' (@allard_local_open_restrict R n k.+1 W O' V).
have integral_C := @menne_3_6_restricted_counterexample_integral R k.+1 l O' W V O'_W open_O' integral_V finite_O'.
have total_C : (C setT <= (d*omega*t^+k.+1)%:E)%E.
  by rewrite /C (@menne_3_6_restricted_counterexample_total R k.+1 l O' W V).
have weight_C H : varifold_weight C H = mu (H `&` O') := @menne_3_6_restricted_counterexample_weight R k.+1 l O' W V H.
have lower_C p : 0 < p <= t -> ((c * omega * p^+k.+1)%:E <= varifold_weight C (U [set` F] p))%E.
  move=> radius_bounds; have in_O' := mono_union [set` F] p t (andP radius_bounds).2.
  by move: (earlier p radius_bounds); rewrite weight_A weight_C (setIidl in_O') (setIidl (subset_trans in_O' O'_O)).
have small_C x p : x \in F -> 0 < p < t ->
    @menne_good_ball R k.+1 l (varifold_weight C) (total_first_variation C) (menne_tilt_measure T C) epsilon x p.
  move=> Fx radius_bounds.
  have t_r := lt_le_trans t_rho rho_r.
  have Sx := (centres x Fx).1.
  have support_x := (support_A x Sx).1 (centres x Fx).2.
  exact: (@menne_3_6_restricted_counterexample_good_ball R k.+1 l O' W V O'_W open_O' integral_V finite_O'
    T x p t epsilon radius_bounds (ball_union x [set` F] t Fx)
    (small x p Sx support_x (andb_true_intro (conj (andP radius_bounds).1 (lt_trans (andP radius_bounds).2 t_r))))).
pose F' := @menne_rescale_centres R n t F.
pose C' := @varifold_blowup R n k.+1 C 0 (t^-1).
have [integral_C' [mass_C' lower_C']] := @menne_3_6_rescale_comparison_bounds R n k.+1 t F C t0 d c
  integral_C total_C lower_C.
have eq_card := @menne_3_6_rescaled_centres_cardinal R k l F t t0.
have nonempty' : F' != fset0.
  by rewrite -cardfs_eq0 eq_card cardfs_eq0.
have slope_C' := @menne_3_6_rescaled_centres_slopes R k l F T t t0 s
  (fun x y Fx Fy => slope x y (centres x Fx).1 (centres y Fy).1).
have omega0 : 0 <= omega := ltW (@euclidean_unit_ball_volumeE R k.+1).2.
have mass_large : (varifold_weight C O' <= (Q%:R*omega*t^+k.+1)%:E)%E.
  rewrite weight_C setIid; apply: le_trans mass_O' _.
  rewrite lee_fin -!mulrA.
  exact: (@ler_wpM2r R _ (mulr_ge0 omega0 (exprn_ge0 _ (ltW t0))) _ _ dQ).
have small_C' := @menne_3_6_rescaled_smallness R k l F T C t t0 epsilon (Q%:R*omega)
  integral_C.1 epsilon0 (mulr_ge0 (ler0n R Q) omega0) mass_large small_C.
exists F', C'; split=> //.
- by split=> //; rewrite eq_card.
Qed.

End FiniteNormalisation.
