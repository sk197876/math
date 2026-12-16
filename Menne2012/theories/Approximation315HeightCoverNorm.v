(** Menne (2010), proof of Lemma 3.15(6), pp. 396–398.
    Select the disjoint inset balls, split their enlarged balls
    at the comparison height threshold, and apply (I)–(IV).
    The null lift in (5) permits replacing the closure of the
    full base by the full base itself in the covering step. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal topology lra ring.
From Federer Require Import EuclideanInnerProduct InnerMetric EuclideanLebesgueDimensions
  EuclideanBallVolume EuclideanClosedBallVolume MetricClosedBalls TopologicalBorel
  BorelFamilyBasic MeasureUP MeasureBasic MeasureSplit MeasureRestriction MeasureAlmostUP
  MeasureAlmostBasic MeasureFiniteClosure MeasureCountableClosure BorelRegularMeasureUP
  ExtendedRealBounds RealNormUP NormMetric MeasurableFunctionUP TotalScalarLpUP RealPower.
From Menne2012 Require Import Approximation315HalfCover Approximation315HalfCoverMass
  Approximation315HeightCoverCases Approximation315HeightStepBound Approximation315FiniteHeight HeightCoverRegions.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightCoverNorm.
Variables (R : realType) (X : choiceType) (n Q : nat).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation omega := (euclidean_unit_ball_volume R n).
Variable pi : X -> Y.
Variables (mu : set X -> \bar R) (F : set Y) (a : Y) (r lambda L p : R).
Variables (d : X -> R) (g : Y -> R).
Local Notation base := (metric_closed_ball a r).
Local Notation defect := (Leb (base `\` F)).
Local Notation C := (((Q%:R : R)+1)*(12:R)^+n).
Local Notation meas Z rho h := (@is_measure_measurable_function R Z
  [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)]
  rho (total_scalar_function h)).
Local Notation Lp mu h := (total_scalar_lp_norm mu p%:E h).

Theorem menne_3_15_finite_height_of_half_ball_estimates :
  is_measure mu -> (mu setT < +oo)%E -> (0 < n)%N -> (0 < Q)%N -> 1 <= p ->
  0 < r -> 0 < lambda <= 1 -> 0 < L <= ((Q%:R : R)+1)^-1 ->
  F `<=` base -> measure_measurable Leb F ->
  (defect <= ((1/2)*omega*(lambda/6*r)^+n)%:E)%E ->
  (forall B, borel_set B -> measure_measurable mu (pi @^-1` B)) ->
  mu (~` (pi @^-1` base)) = 0%E -> mu (pi @^-1` (closure F `\` F)) = 0%E ->
  meas X mu d -> meas Y (measure_restrict Leb F) g ->
  (forall x, 0 <= d x) -> (forall y, 0 <= g y) ->
  (forall y z, F y -> F z -> g y-g z <= L*mdist y z) ->
  (forall t : R, 0 < t ->
    (mu ((pi @^-1` F) `&` [set x | (t < d x)%R]) <=
      (2*Q%:R : R)%:E * Leb (F `&` [set y | (t < g y)%R]))%E) ->
  (forall (c y : Y) (t : R), 0 < t <= lambda/6*r ->
    (metric_closed_ball c t `&` F) y ->
    let E := metric_closed_ball c (5*t) `&` base in
    (forall x, E (pi x) -> d x <= 6*L*t+g y) /\
    (mu (pi @^-1` E) <= C%:E * Leb (metric_closed_ball c t))%E) ->
  (Lp mu d <= ((12^+n.+1*Q%:R : R)%:E) * Lp (measure_restrict Leb F) g +
    ((8*(12:R)^+n.+1)*(real_power omega (n%:R)^-1)^-1*
      real_power (fine defect) (p^-1+(n%:R)^-1))%:E)%E.
Proof.
move=> measure_mu finite_mu n0 Q0 p1 r0 /andP [l0 l1] L_range F_base meas_F small
  lift_meas outside null_boundary d_meas g_meas d0 g0 g_lip full local_estimate.
have measure_Leb := @euclidean_lebesgue_is_measure R n.
have u_range : 0 < lambda/6 <= 1.
  apply/andP; split; first by rewrite divr_gt0 ?ltr0n.
  by rewrite ler_pdivrMr ?ltr0n // mul1r; apply: le_trans l1 _; rewrite ler1n.
have [I [center [pick [t [count_I [ball_info [disjoint cover]]]]]]] :=
  @menne_3_15_disjoint_half_cover R n a r (lambda/6) F r0 u_range meas_F small.
pose E i := metric_closed_ball (center i) (5*t i) `&` base.
pose region i := pi @^-1` E i.
pose h i := g (pick i).
pose J := [set i | I i /\ 18*L*t i <= h i].
pose K := I `\` J.
pose UJ := \bigcup_(i in J) region i.
pose UK := \bigcup_(i in K) region i.
pose A := pi @^-1` F.
have radius i (hi : I i) := (ball_info i hi).1.
have rep i (hi : I i) := (ball_info i hi).2.1.
have in_base i (hi : I i) := (ball_info i hi).2.2.1.
have balance i (hi : I i) := (ball_info i hi).2.2.2.1.
have pick_in i (hi : I i) := (ball_info i hi).2.2.2.2.
have disjoint_balls i j (hi : I i) (hj : I j) (neq : i != j) y (iy : i y) (jy : j y) : False.
  have pair : (i `&` j) y := conj iy jy.
  have different : i <> j by move=> eq; move: neq; rewrite eq eqxx.
  by move: pair; rewrite (disjoint i j hi hj different).
have meas_ball i (hi : I i) : measure_measurable Leb i.
  rewrite (rep i hi); apply: (borel_regular_borel_measurable measure_Leb (euclidean_lebesgue_borel_regular R n)).
  exact: (closed_borel_set (@metric_closed_ball_closed R Y (center i) (t i))).
have local_info i (hi : I i) : (forall x, region i x -> d x <= 6*L*t i+h i) /\
    (mu (region i) <= C%:E * Leb i)%E.
  have where_pick : (metric_closed_ball (center i) (t i) `&` F) (pick i).
    by rewrite -(rep i hi); exact: pick_in i hi.
  have [height mass] := local_estimate (center i) (pick i) (t i) (radius i hi) where_pick.
  split; first exact: height.
  have volumeE : Leb i = Leb (metric_closed_ball (center i) (t i)) by congr Leb; exact: rep i hi.
  by rewrite volumeE; exact: mass.
have lip i y (hi : I i) (iy : i y) (Fy : F y) : h i-2*L*t i <= g y.
  have [yi Fp] := pick_in i hi.
  have picked : metric_closed_ball (center i) (t i) (pick i).
    exact: (eq_ind i (fun B => B (pick i)) yi _ (rep i hi)).
  rewrite (rep i hi) in iy.
  have distance := metric_triangle (pick i) (center i) y.
  rewrite [mdist (pick i) (center i)]metric_sym in distance.
  have first : mdist (center i) (pick i) <= t i := picked.
  have second : mdist (center i) y <= t i := iy.
  have two : mdist (pick i) y <= 2*t i by lra.
  have ler_base := ler_wpM2l (ltW (andP L_range).1) two.
  have ler_g := g_lip (pick i) y Fp Fy.
  rewrite /h; lra.
have mass_U := @menne_3_15_half_cover_mass R Y (set Y) Leb measure_Leb base F I id count_I
  meas_F meas_ball in_base disjoint_balls balance.
have finite_defect : defect \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_Leb _)).
  apply: le_lt_trans small _; by rewrite ltey.
have defectE := fineK finite_defect.
have finite_U : (Leb (\bigcup_(i in I) i) < +oo)%E.
  apply: le_lt_trans mass_U _.
  by rewrite -defectE -EFinM ltey.
have delta0 : (0 : R) <= fine defect.
  by rewrite -lee_fin defectE; exact: measure_nonnegative.
pose b := fine (Leb (\bigcup_(i in I) i)).
have vol_U : Leb (\bigcup_(i in I) i) = b%:E.
  symmetry; apply: fineK.
  by rewrite (ge0_fin_numE (measure_nonnegative measure_Leb _)).
have b_range : 0 <= b <= 2*fine defect.
  apply/andP; split.
  - by rewrite -lee_fin -vol_U; exact: measure_nonnegative.
  - by rewrite -lee_fin EFinM -vol_U defectE.
have radius0 i (hi : I i) := ltW (andP (radius i hi)).1.
have vol_ball i (hi : I i) : Leb i = (omega*(t i)^+n)%:E.
  have volumeE : Leb i = Leb (metric_closed_ball (center i) (t i)) by congr Leb; exact: rep i hi.
  rewrite volumeE; exact: euclidean_closed_ball_normalized_volume (radius0 i hi).
have [u [u_meas [u0 [on_ball u_bound]]]] :=
  @menne_3_15_height_balanced_step R Y (set Y) n Leb I id t omega p (fine defect) b
    measure_Leb n0 (euclidean_unit_ball_volumeE R n).2 p1 delta0 b_range
    count_I meas_ball disjoint_balls radius0 vol_U vol_ball.
have C0 : 0 <= C by rewrite mulr_ge0 ?addr_ge0 ?ler0n ?ler01 ?exprn_ge0 ?ler0n.
have measure_J := @menne_3_15_height_high_superlevel R X Y (set Y) mu Leb measure_mu measure_Leb
  I region id F t h d g C L count_I C0 (ltW (andP L_range).1) radius0
  meas_ball meas_F disjoint_balls (fun i hi => (local_info i hi).2) balance
  (fun i x hi hx => (local_info i hi).1 x hx) lip.
have measure_K := @menne_3_15_height_low_superlevel R X Y (set Y) mu Leb measure_mu measure_Leb
  I region id t h d u C L count_I C0 meas_ball disjoint_balls
  (fun i hi => (local_info i hi).2) (fun i x hi hx => (local_info i hi).1 x hx) on_ball.
have borel_E i : borel_set (E i).
  apply: closed_borel_set.
  exact: (closedI (@metric_closed_ball_closed R Y (center i) (5*t i)) (@metric_closed_ball_closed R Y a r)).
have [meas_A [meas_J [meas_K cover_all]]] :=
  @menne_height_cover_regions R X (set Y) Y pi mu F base I J E measure_mu lift_meas outside
    null_boundary count_I (fun _ hi => hi.1) (fun i _ => borel_E i) cover.
have F_finite : (measure_restrict Leb F setT < +oo)%E.
  rewrite /measure_restrict setIT; apply: le_lt_trans (measure_mono measure_Leb F_base) _.
  by rewrite (euclidean_closed_ball_normalized_volume _ (ltW r0)) ltey.
pose W := (8*(real_power omega (n%:R)^-1)^-1*real_power (fine defect) (p^-1+(n%:R)^-1))%:E.
have estimate := @menne_3_15_finite_height_of_superlevels R X Y n Q mu Leb measure_mu measure_Leb
  setT A UJ UK F d g u p L W Q0 p1 L_range finite_mu F_finite
  (@euclidean_lebesgue_countably_measurable R n) (measure_measurable_whole measure_mu)
  meas_A meas_J meas_K cover_all d_meas g_meas u_meas d0 g0 u0
  (fun s hs => full s hs) (fun s _ => measure_J s) (fun s _ => measure_K s) u_bound.
have whole : measure_restrict mu setT = mu by apply: funext=> S; rewrite /measure_restrict setTI.
have normalize : (12:R)^+n.+1*(8*(real_power omega (n%:R)^-1)^-1*
    real_power (fine defect) (p^-1+(n%:R)^-1)) =
    (8*(12:R)^+n.+1)*(real_power omega (n%:R)^-1)^-1*
    real_power (fine defect) (p^-1+(n%:R)^-1) by ring.
by rewrite whole /W -EFinM normalize in estimate.
Qed.

End HeightCoverNorm.
