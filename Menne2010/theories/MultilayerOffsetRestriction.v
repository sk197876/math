(** Menne (2010), proof of Lemma 3.11, pp. 384–385. Keep the
    finite centre set chosen by the lower density sum. Restrict
    to the union of the outer balls and apply Lemma 3.6 there
    before passing to the weak limit. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricSubsetBackground MetricClosedBalls CoveringFamilyUP EuclideanBallVolume MetricDensities
  MeasureUP MeasureBasic MeasureSupport NonnegativeSum NonnegativeSumSupport FiniteCoverMeasureBounds.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries AllardLocalVarifolds
  AllardLocalVarifoldOpenRestriction AllardLocalWeightRegularity AllardLocalFirstVariation AllardFirstVariationFunctional
  AllardCompactnessStatement.
From Menne2010 Require Import MultilayerStatements MultilayerMonotonicityStatement MultilayerMonotonicity
  MultilayerCounterexampleRestriction ApproximationPreliminaries.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerOffsetRestriction.
Variables (R : realType) (k l : nat).
Local Notation n := (k.+1+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation pi := (@grassmann_bundle_point R n k.+1).
Local Notation L W := (@metric_subset R GB (pi @^-1` W)).
Local Notation omega := (euclidean_unit_ball_volume R k.+1).
Local Notation B a u := (@metric_open_ball R X a u).
Local Notation K a u := (@metric_closed_ball R X a u).
Local Notation U S u := (\bigcup_(x in S) B x u).

Theorem menne_3_11_restrict_to_selected_balls (Q : nat) (delta s : R) :
  (0 < l)%N -> (0 < Q)%N -> 0 < delta <= 1 -> 0 <= s < 1 ->
  exists epsilon : R, 0 < epsilon /\
  forall (W : set X) (V : set (L W) -> \bar R) (F : {fset X}) (T : projection_grassmann R n k.+1) (r M : R),
    let O := U [set` F] r in
    let mu := local_varifold_weight V in
    let variation := @allard_local_total_first_variation R n k.+1 W V in
    let P := (set_val T : Hom E E) in
    let A := @allard_local_to_ambient R n k.+1 O (@allard_local_open_restrict R n k.+1 W O V) in
    (#|`F| <= Q)%N -> O `<=` W -> 0 < r -> 0 <= M -> is_local_integral_varifold V ->
    menne_locally_bounded_variation V ->
    (forall x y, x \in F -> y \in F -> N (P (y-x)) <= s*N (y-x)) ->
    (((Q%:R-1+delta)%:E <= nonnegative_sum [set` F] (lower_metric_density k.+1 mu))%E) ->
    (forall x, x \in F -> (mu (B x r) <= (M*omega*r^+k.+1)%:E)%E) ->
    (forall x p, x \in F -> 0 < p < r -> menne_good_ball mu variation (menne_local_tilt T V) epsilon x p) ->
    [ /\ is_integral_varifold A, (A setT <= (Q%:R*M*omega*r^+k.+1)%:E)%E,
      (forall H, H `<=` O -> varifold_weight A H = mu H),
      (forall p, 0 < p <= r -> (((Q%:R-delta)*omega * p^+k.+1)%:E <= varifold_weight A (U [set` F] p))%E) &
      forall x p, x \in F -> 0 < p < r -> menne_good_ball (varifold_weight A) (total_first_variation A)
        (menne_tilt_measure T A) epsilon x p ].
Proof.
move=> l0 Q0 delta_bounds s_bounds.
have [epsilon [eps0 bound]] := @menne_3_6 R l k.+1 Q delta s l0 (ltn0Sn k) Q0 delta_bounds s_bounds.
exists epsilon; split=> // W V F T r M O mu variation P A card_F O_W r0 M0 integral_V bounded_V
  slope_F density_sum mass small.
have open_O : open O by apply: bigcup_open=> x _; exact: metric_open_ball_open.
have ball_inside x : x \in F -> B x r `<=` O by move=> Fx y near; exists x.
have measure_mu := allard_local_weight_is_measure integral_V.1.
have cover : O `<=` \bigcup_(i : F) B (val i) r.
  by move=> y [x Fx close]; exists (Sub x Fx : F).
have summable_mass : (mu O <= (Q%:R*M*omega*r^+k.+1)%:E)%E.
  apply: le_trans (@measure_finite_indexed_cover R X F mu measure_mu O (fun i => B (val i) r) cover) _.
  apply: le_trans (_ : (\sum_(i : F) mu (B (val i) r) <= \sum_(i : F) (M*omega*r^+k.+1)%:E)%E) _.
  - by apply: lee_sum=> i _; exact: (mass _ (valP i)).
  - rewrite sumEFin sumr_const cardT -cardE -cardfE -(mulr_natl (M*omega*r^+k.+1) #|`F|) lee_fin -!mulrA.
    have nonnegative : 0 <= M*(omega*r^+k.+1) := mulr_ge0 M0
      (mulr_ge0 (ltW (@euclidean_unit_ball_volumeE R k.+1).2) (exprn_ge0 _ (ltW r0))).
    apply: (@ler_wpM2r R _ nonnegative).
    by rewrite ler_nat.
have finite_O := le_lt_trans summable_mass (ltry _).
have integral_A := @menne_3_6_restricted_counterexample_integral R k.+1 l O W V O_W open_O integral_V finite_O.
have weight_A H : H `<=` O -> varifold_weight A H = mu H.
  by move=> H_O; rewrite /A (@menne_3_6_restricted_counterexample_weight R k.+1 l O W V H) (setIidl H_O).
pose V' := @allard_local_open_restrict R n k.+1 W O V.
have integral_V' := allard_local_open_restrict_integral O_W open_O integral_V.
have bounded_V' := @menne_open_restrict_bounded_variation R k.+1 l W O O_W open_O V integral_V.1 bounded_V.
have weight_V' : local_varifold_weight V' = varifold_weight A.
  apply: funext=> H; rewrite /V' allard_local_open_restrict_weight.
  exact: esym (@menne_3_6_restricted_counterexample_weight R k.+1 l O W V H).
have local_density x : x \in F -> lower_metric_density k.+1 (local_varifold_weight V') x = lower_metric_density k.+1 mu x.
  move=> Fx; rewrite weight_V'.
  apply: (@menne_3_6_restricted_counterexample_lower_density R k.+1 l O W V open_O x).
  exact: (ball_inside x Fx x (ltac:(by rewrite /metric_open_ball /mkset mdistxx))).
have density_V' : ((Q%:R-1+delta)%:E <= nonnegative_sum [set` F]
    (lower_metric_density k.+1 (local_varifold_weight V')))%E.
  by rewrite (@nonnegative_sum_ext R X [set` F] _ _ local_density).
have good_V' x p : x \in F -> 0 < p < r ->
    menne_good_ball (local_varifold_weight V') (allard_local_total_first_variation V') (menne_local_tilt T V') epsilon x p.
  move=> Fx pr.
  have K_O : K x p `<=` O by move=> y near; exact: (ball_inside x Fx y (le_lt_trans near (andP pr).2)).
  rewrite /menne_good_ball /V' allard_local_open_restrict_weight (setIidl K_O)
    (allard_local_open_restrict_variation O_W open_O integral_V.1 K_O)
    (@menne_open_restrict_tilt R k.+1 l W O open_O T V _ integral_V.1 K_O).
  exact: (small x p Fx pr).
split; first exact: integral_A.
- by rewrite /A (@menne_3_6_restricted_counterexample_total R k.+1 l O W V).
- exact: weight_A.
- move=> p pr; rewrite -weight_V'.
  exact: (bound [set` F] T r V' r0 slope_F integral_V' bounded_V' density_V'
    (fun x q Fx _ qr => good_V' x q Fx qr) p pr).
- move=> x p Fx pr.
  exact: (@menne_3_6_restricted_counterexample_good_ball R k.+1 l O W V O_W open_O integral_V finite_O
    T x p r epsilon pr (ball_inside x Fx) (small x p Fx pr)).
Qed.

End MultilayerOffsetRestriction.
