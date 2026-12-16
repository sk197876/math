(** Menne (2012), proof of Lemma 5.7(8), pp. 33–35.
    Choose the disjoint inset balls. Apply the estimates on
    the full fibres and on the two classes of enlarged balls,
    and insert the norm bound for the step function of their
    radii. All coefficients can be bounded by a constant of
    the base dimension times Q. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal topology lra ring.
From Federer Require Import EuclideanInnerProduct InnerMetric EuclideanLebesgueDimensions
  EuclideanBallVolume EuclideanClosedBallVolume MetricClosedBalls TopologicalBorel BorelRegularMeasureUP
  MeasureUP MeasureBasic MeasureRestriction MeasurableFunctionUP MeasureLpNorm TotalScalarLpUP RealNormUP NormMetric
  RealPower.
From Menne2012 Require Import Approximation315HalfCover Approximation315HalfCoverMass HeightCoverRegions
  Lemma57HeightCoverCases Lemma57HeightStep Lemma57HeightFinite.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonHeightCoverNorm.
Variables (R : realType) (X : choiceType) (m Q : nat).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation C := (((Q%:R : R)+1)*(12:R)^+m).

Definition menne2012_5_7_8_height_constant :=
  Num.max (2+(12:R)^+m.+1) (4*(12:R)^+m.+2*(real_power omega (m%:R)^-1)^-1).

Lemma menne2012_5_7_8_height_constant_positive : 0 < menne2012_5_7_8_height_constant.
Proof. by rewrite /menne2012_5_7_8_height_constant lt_max; apply/orP; left; rewrite addr_gt0 ?ltr0n ?exprn_gt0. Qed.

Variables (pi : X -> Y) (psi : set X -> \bar R) (F : set Y).
Variables (a : Y) (rho lambda p : R) (d : X -> R) (g : Y -> R).
Local Notation base := (metric_closed_ball a rho).
Local Notation deficit := (Leb (base `\` F)).
Local Notation meas Z mu h := (@is_measure_measurable_function R Z
  [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)]
  mu (total_scalar_function h)).
Local Notation Lp mu h := (total_scalar_lp_norm mu p%:E h).
Local Notation Gamma := menne2012_5_7_8_height_constant.

Theorem menne2012_5_7_8_finite_of_half_ball_estimates :
  is_measure psi -> (psi setT < +oo)%E -> (0 < m)%N -> (0 < Q)%N -> 1 <= p ->
  0 < rho -> 0 < lambda <= 1 -> F `<=` base -> measure_measurable Leb F ->
  (deficit <= ((1/2)*omega*(lambda/6*rho)^+m)%:E)%E ->
  (forall B, borel_set B -> measure_measurable psi (pi @^-1` B)) ->
  psi (~` (pi @^-1` base)) = 0%E -> psi (pi @^-1` (closure F `\` F)) = 0%E ->
  meas X psi d -> meas Y (measure_restrict Leb F) g ->
  (forall x, 0 <= d x) -> (forall y, 0 <= g y) ->
  (forall y z, F y -> F z -> g y-g z <= 4*mdist y z) ->
  (forall s : R, 0 < s ->
    (psi ((pi @^-1` F) `&` [set x | (s < d x)%R]) <=
      (2*Q%:R : R)%:E * Leb (F `&` [set y | (s < g y)%R]))%E) ->
  (forall (c y : Y) (t : R), 0 < t <= lambda/6*rho -> (metric_closed_ball c t `&` F) y ->
    let EE := metric_closed_ball c (5*t) `&` base in
    (forall x, EE (pi x) -> d x <= 24*t+g y) /\
    (psi (pi @^-1` EE) <= C%:E * Leb (metric_closed_ball c t))%E) ->
  (Lp psi d <= (Gamma*Q%:R)%:E *
    (Lp (measure_restrict Leb F) g + (real_power (fine deficit) (p^-1+(m%:R)^-1))%:E))%E.
Proof.
move=> measure_psi finite_psi m0 Q0 p1 rho0 /andP [l0 l1] F_base meas_F small
  lift_meas outside null_boundary d_meas g_meas d0 g0 g_lip full local_estimate.
have measure_Leb := @euclidean_lebesgue_is_measure R m.
have u_range : 0 < lambda/6 <= 1.
  apply/andP; split; first by rewrite divr_gt0 ?ltr0n.
  by rewrite ler_pdivrMr ?ltr0n // mul1r; apply: le_trans l1 _; rewrite ler1n.
have [I [center [pick [t [count_I [ball_info [disjoint cover]]]]]]] :=
  @menne_3_15_disjoint_half_cover R m a rho (lambda/6) F rho0 u_range meas_F small.
pose E i := metric_closed_ball (center i) (5*t i) `&` base.
pose region i := pi @^-1` E i.
pose h i := g (pick i).
pose J := [set i | I i /\ 24*t i <= h i].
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
  rewrite (rep i hi); apply: (borel_regular_borel_measurable measure_Leb (euclidean_lebesgue_borel_regular R m)).
  exact: (closed_borel_set (@metric_closed_ball_closed R Y (center i) (t i))).
have ball_volume i (hi : I i) : Leb i = Leb (metric_closed_ball (center i) (t i)) by congr Leb; exact: rep i hi.
have pick_ball i (hi : I i) : (metric_closed_ball (center i) (t i) `&` F) (pick i).
  by rewrite -(rep i hi); exact: pick_in i hi.
have local_info i (hi : I i) : (forall x, region i x -> d x <= 24*t i+h i) /\
    (psi (region i) <= C%:E * Leb i)%E.
  by rewrite (ball_volume i hi); exact: (local_estimate (center i) (pick i) (t i) (radius i hi) (pick_ball i hi)).
have lip i y (hi : I i) (iy : i y) (Fy : F y) : h i-8*t i <= g y.
  have [yi Fp] := pick_ball i hi.
  rewrite (rep i hi) in iy.
  have distance := metric_triangle (pick i) (center i) y.
  rewrite [mdist (pick i) (center i)]metric_sym in distance.
  have first : mdist (center i) (pick i) <= t i := yi.
  have second : mdist (center i) y <= t i := iy.
  have g_compare := g_lip (pick i) y Fp Fy.
  rewrite /h; lra.
have total_ball_volume := @menne_3_15_half_cover_mass R Y (set Y) Leb measure_Leb base F I id count_I
  meas_F meas_ball in_base disjoint_balls balance.
have deficit_finite : deficit \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_Leb _)).
  apply: le_lt_trans small _; by rewrite ltey.
have deficitE := fineK deficit_finite.
have total_finite : (Leb (\bigcup_(i in I) i) < +oo)%E.
  apply: le_lt_trans total_ball_volume _.
  by rewrite -deficitE -EFinM ltey.
have delta0 : (0 : R) <= fine deficit by rewrite -lee_fin deficitE; exact: measure_nonnegative.
pose b := fine (Leb (\bigcup_(i in I) i)).
have totalE : Leb (\bigcup_(i in I) i) = b%:E.
  symmetry; apply: fineK; by rewrite (ge0_fin_numE (measure_nonnegative measure_Leb _)).
have b_range : 0 <= b <= 2*fine deficit.
  apply/andP; split; first by rewrite -lee_fin -totalE; exact: measure_nonnegative.
  by rewrite -lee_fin EFinM -totalE deficitE.
have radius0 i (hi : I i) := ltW (andP (radius i hi)).1.
have vol_ball i (hi : I i) : Leb i = (omega*(t i)^+m)%:E.
  rewrite (ball_volume i hi); exact: euclidean_closed_ball_normalized_volume (radius0 i hi).
have [u [u_meas [u0 [on_ball u_bound]]]] :=
  @menne2012_5_7_8_balanced_step R Y (set Y) m Leb I id t omega p (fine deficit) b
    measure_Leb m0 (euclidean_unit_ball_volumeE R m).2 p1 delta0 b_range
    count_I meas_ball disjoint_balls radius0 totalE vol_ball.
have C0 : 0 <= C by rewrite mulr_ge0 ?addr_ge0 ?ler0n ?ler01 ?exprn_ge0 ?ler0n.
have measure_J := @menne2012_5_7_8_high_superlevel R X Y (set Y) psi Leb measure_psi measure_Leb
  I region id F t h d g C count_I C0 meas_ball meas_F disjoint_balls
  (fun i hi => (local_info i hi).2) balance (fun i x hi hx => (local_info i hi).1 x hx) lip.
have measure_K := @menne2012_5_7_8_low_superlevel R X Y (set Y) psi Leb measure_psi measure_Leb
  I region id t h d u C count_I C0 meas_ball disjoint_balls
  (fun i hi => (local_info i hi).2) (fun i x hi hx => (local_info i hi).1 x hx) on_ball.
have borel_E i : borel_set (E i).
  apply: closed_borel_set.
  exact: (closedI (@metric_closed_ball_closed R Y (center i) (5*t i)) (@metric_closed_ball_closed R Y a rho)).
have [meas_A [meas_J [meas_K cover_all]]] :=
  @menne_height_cover_regions R X (set Y) Y pi psi F base I J E measure_psi lift_meas outside
    null_boundary count_I (fun _ hi => hi.1) (fun i _ => borel_E i) cover.
have finite_F : (measure_restrict Leb F setT < +oo)%E.
  rewrite /measure_restrict setIT; apply: le_lt_trans (measure_mono measure_Leb F_base) _.
  by rewrite (euclidean_closed_ball_normalized_volume _ (ltW rho0)) ltey.
have height := @menne2012_5_7_8_finite_of_superlevels R X Y m Q psi Leb A UJ UK F d g u p
  measure_psi measure_Leb Q0 p1 finite_psi finite_F (@euclidean_lebesgue_countably_measurable R m)
  meas_A meas_J meas_K cover_all d_meas g_meas u_meas d0 g0 u0
  full (fun s _ => measure_J s) (fun s _ => measure_K s).
apply: le_trans height _.
have omega_inv0 : 0 <= (real_power omega (m%:R)^-1)^-1 by rewrite invr_ge0 real_power_nonnegative.
have norm_g0 : (0 <= Lp (measure_restrict Leb F) g)%E.
  exact: (@measure_lp_norm_nonnegative R Y R^o (fun x : R => `|x|)
    (scalar_absolute_value_norm R) (measure_restrict Leb F) p (total_scalar_function g)
    (measure_restrict_is_measure measure_Leb F) p1 g_meas).
have power0 : (0 <= (real_power (fine deficit) (p^-1+(m%:R)^-1))%:E)%E by rewrite lee_fin real_power_nonnegative.
rewrite (ge0_muleDr _ norm_g0 power0); apply: leeD.
- have coefficient : (((2*Q%:R + Q%:R*(12:R)^+m.+1)%:E) <= (Gamma*Q%:R)%:E)%E.
    rewrite lee_fin.
    have le_Gamma : 2+(12:R)^+m.+1 <= Gamma by rewrite /Gamma le_max lexx.
    have scale := ler_wpM2r (ler0n R Q) le_Gamma.
    have regroup : (2*(Q%:R : R) + Q%:R*(12:R)^+m.+1) = (2+(12:R)^+m.+1)*Q%:R by ring.
    by rewrite regroup.
  exact: (lee_wpmul2r norm_g0 coefficient).
- have coeff0 : (0 <= ((Q%:R : R)*(12:R)^+m.+2)%:E)%E by rewrite lee_fin mulr_ge0 ?ler0n ?exprn_ge0.
  apply: le_trans (lee_wpmul2l coeff0 u_bound) _.
  rewrite -EFinM.
  have factor : (Q%:R*(12:R)^+m.+2)*(4*(real_power omega (m%:R)^-1)^-1*
      real_power (fine deficit) (p^-1+(m%:R)^-1)) =
      ((4*(12:R)^+m.+2*(real_power omega (m%:R)^-1)^-1)*Q%:R)*
      real_power (fine deficit) (p^-1+(m%:R)^-1) by ring.
  have le_Gamma : 4*(12:R)^+m.+2*(real_power omega (m%:R)^-1)^-1 <= Gamma.
    by rewrite /Gamma le_max lexx orbT.
  have coefficient : (((4*(12:R)^+m.+2*(real_power omega (m%:R)^-1)^-1)*Q%:R)%:E <= (Gamma*Q%:R)%:E)%E.
    rewrite lee_fin; exact: (ler_wpM2r (ler0n R Q) le_Gamma).
  rewrite factor EFinM; exact: (lee_wpmul2r power0 coefficient).
Qed.

End ComparisonHeightCoverNorm.
