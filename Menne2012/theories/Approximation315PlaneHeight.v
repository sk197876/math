(** Menne (2010), Lemma 3.15(6), pp. 390 and 396–398.
    The finite-exponent height bound and the supremum bound
    follow from the preceding full-fibre, coarea and null-lift
    conclusions and the application of 3.12(1) to each full fibre. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm Hom MetricClosedBalls CoveringFamilyUP MeasureSupport MetricSetDistanceUP
  MetricSetDistanceBasic MetricDensities PartialFunctionUP PartialFunctionBasic EuclideanLebesgueDimensions
  EuclideanBallVolume MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  BorelRegularMeasureUP TopologicalBorel ContinuousBorelPreimages NormMetricScaleContinuity LipschitzUP
  MeasureLpNorm MeasureEssentialNorm TotalScalarLpUP TotalScalarCutoff MeasureExponentDomain RealPower RealPowerDivision
  RealNormUP NormMetric MeasurableAlmostModification MeasureLpNormAlmostEquality
  ExtendedPositivePower ExtendedRealBounds.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import MultiplePoints MatchingMetric ApproximationStatement Approximation315PlaneSupport.
From Menne2012 Require Import Lemma57Statement Lemma57Geometry ProjectionPairGeometry
  Approximation315Function Approximation315PlaneSupremum Approximation315HeightPlaneCover
  Approximation315HeightCoverNorm HeightMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PlaneHeight.
Variables (R : realType) (n m Q : nat).
Local Notation IP k := (@euclidean_inner_productP R k).
Local Notation E := (R_n R (n.+1+m)).
Local Notation X := (inner_metric_space (IP (n.+1+m))).
Local Notation Z := (inner_metric_space (IP m)).
Local Notation Y0 := (inner_metric_space (IP n.+1)).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation omega := (euclidean_unit_ball_volume R n.+1).
Local Notation N := (inner_norm (IP (n.+1+m))).
Variables (T : projection_grassmann R (n.+1+m) n.+1)
  (pi : Hom E (R_n R n.+1)) (sigma : Hom E (R_n R m)).
Hypothesis projections : menne_3_14_projections T pi sigma.
Local Notation Tm := (set_val T : Hom E E).
Local Notation proj := (pi : X -> Y0).
Variables (mu : set X -> \bar R) (A H : set X) (a : X)
  (r lambda L lambda312 : R) (h : \bar R).
Local Notation C := (menne_cylinder T a r h).
Local Notation Y := (menne_3_15_Y mu pi A Q a r).
Local Notation f := (menne_3_15_f mu pi sigma A Q).
Local Notation base := (metric_closed_ball (pi a : Y0) r).
Local Notation deficit := (Leb (base `\` Y)).
Local Notation psi := (measure_restrict mu H).
Local Notation Xs y := (menne_3_15_positive_fibre mu pi A y).
Variables (S : menne_multiple_point_space Z Q) (d : X -> R).
Local Notation g := (fun y : Y0 => menne_matching_distance (f y) S).
Local Notation omega_inv := ((real_power omega (n.+1%:R)^-1)^-1).
Local Notation Gamma := (8*omega_inv).

Theorem menne_3_15_6_plane_height (p : R) :
  is_measure mu -> (forall B, borel_set B -> measure_measurable mu B) -> (mu H < +oo)%E ->
  (0 < Q)%N -> 0 < r -> 0 < lambda <= 1 -> 2*lambda <= lambda312 ->
  0 < L <= ((Q%:R : R)+1)^-1 -> H `<=` C -> measure_measurable Leb Y ->
  (deficit <= ((1/2)*omega*(lambda*r/6)^+n.+1)%:E)%E -> 1 <= p ->
  is_metric_set_distance (measure_support (menne_qvalued_plane sigma S)) d ->
  is_metric_lipschitz_bound Y f L ->
  [set (pi x, sigma x) | x in H `&` proj @^-1` Y] = menne_qvalued_graph Y f ->
  (forall x, H x -> forall y, Y y -> metric_closed_ball (pi x : Y0) (lambda*r) y ->
    exists2 z, A z /\ pi z = y &
      (exists k : nat, (0 < k)%N /\ partial_function_graph (metric_density n.+1 mu) z (k%:R)%:E) /\
      N ((z-x)-Tm (z-x)) <= L*N (Tm (z-x))) ->
  (forall B, B `<=` Y -> (mu (A `&` proj @^-1` B) <= (2*Q%:R : R)%:E * Leb B)%E) ->
  mu (H `&` proj @^-1` (closure Y `\` Y)) = 0%E ->
  (forall y tau, Y y -> 0 < tau <= lambda312*r ->
    (mu (\bigcup_(x in Xs y) metric_closed_ball x tau) <= ((Q%:R+1)*omega*tau^+n.+1)%:E)%E) ->
  (measure_lp_norm psi Num.norm p (partial_function_total d) <=
    ((12:R)^+n.+2*Q%:R)%:E *
      (measure_lp_norm (measure_restrict Leb Y) Num.norm p (partial_function_total g) +
        Gamma%:E * extended_positive_power deficit (p^-1+(n.+1%:R)^-1)))%E /\
  forall x, H x -> ((d x)%:E <=
    measure_essential_norm (measure_restrict Leb Y) Num.norm (partial_function_total g) +
    2%:E * extended_positive_power (deficit*(omega^-1)%:E) (n.+1%:R)^-1)%E.
Proof.
move=> measure_mu borel_mu finite_H Q0 r0 lambda_range lambda_le L_range H_C meas_Y small p1
  distance lip_f graph point coarea null_boundary fibre_mass.
have omega0 := (euclidean_unit_ball_volumeE R n.+1).2.
have measure_Leb := @euclidean_lebesgue_is_measure R n.+1.
have measure_psi := measure_restrict_is_measure measure_mu H.
have finite_psi : (psi setT < +oo)%E by rewrite /measure_restrict setIT.
have y_base : Y `<=` base by move=> y [].
have x_base x : H x -> base (pi x).
  move=> Hx; change (mdist (pi a : Y0) (pi x) <= r).
  rewrite (@menne_projection_distanceE R n.+1 m pi sigma a x).1.
  exact: ((menne_cylinder_projections projections a x r h).1 (H_C _ Hx)).1.
have L1 : L <= 1.
  have compare : 1 <= (Q%:R+1 : R) by rewrite addrC lerDl ler0n.
  apply: le_trans (andP L_range).2 _.
  by rewrite invf_le1 ?(lt_le_trans ltr01 compare).
have proj_cont : continuous proj.
  apply: (@metric_fixed_lipschitz_continuous R X Y0 _ 1 ler01)=> x y.
  by rewrite mul1r; exact: (menne_projection_distance projections x y).1.
have lift_meas B : borel_set B -> measure_measurable psi (proj @^-1` B).
  move=> B_borel; apply: measure_restrict_measurable; apply: borel_mu.
  exact: (@continuous_borel_preimage X Y0 proj proj_cont B B_borel).
have psi_borel B : borel_set B -> measure_measurable psi B.
  by move=> B_borel; apply: measure_restrict_measurable; exact: borel_mu.
have outside : psi (~` (proj @^-1` base)) = 0%E.
  rewrite /measure_restrict.
  have -> : H `&` (~` (proj @^-1` base)) = set0.
    by apply/seteqP; split=> x //; move=> [Hx not_B]; exact: not_B (x_base x Hx).
  exact: measure_empty measure_mu.
have g_diff y z : Y y -> Y z -> g y-g z <= L*mdist y z.
  move=> hy hz.
  have ht := menne_matching_distance_triangle (f y) (f z) S.
  rewrite lerBlDr; exact: le_trans ht (lerD (lip_f.2 y z hy hz) (lexx _)).
have g_absolute y z : Y y -> Y z -> `|g y-g z| <= L*mdist y z.
  move=> hy hz; rewrite ler_norml; apply/andP; split; last exact: g_diff y z hy hz.
  rewrite lerNl opprB metric_sym; exact: g_diff z y hz hy.
have g_meas := @menne_height_restricted_lipschitz_measurable R Y0 Leb Y g L measure_Leb
  (fun B => @borel_regular_borel_measurable R Y0 Leb measure_Leb (euclidean_lebesgue_borel_regular R n.+1) B)
  (ltW (andP L_range).1) g_absolute.
have d_meas := @menne_height_restricted_lipschitz_measurable R X psi setT d 1 measure_psi psi_borel ler01
  (fun x z _ _ => ltac:(by rewrite mul1r; exact: metric_set_distance_lipschitz_one distance x z)).
have restrict_whole : measure_restrict psi setT = psi by apply: funext=> B; rewrite /measure_restrict setTI.
rewrite restrict_whole in d_meas.
have d0 x := @metric_set_distance_nonnegative R X _ d distance x.
have g0 y : 0 <= g y := @mdist_ge0 R (menne_multiple_point_space Z Q) (f y) S.
pose dist := total_scalar_cutoff H d.
have cut_equal : measure_almost_equal psi (total_scalar_function d) (total_scalar_function dist).
  have on_H : measure_almost_everywhere psi H.
    by rewrite /measure_almost_everywhere /measure_restrict setICr (measure_empty measure_mu).
  apply: (measure_almost_everywhere_mono measure_psi _ on_H)=> x Hx.
  exists (d x); split; first by [].
  change (dist x = d x); exact: (@total_scalar_cutoff_on R X H d x Hx).
have meas_dist := measurable_function_almost_equal measure_psi d_meas cut_equal.
have norm_cut := @measure_lp_norm_almost_equal R X R^o Num.norm (scalar_absolute_value_norm R)
  psi measure_psi p (total_scalar_function d) (total_scalar_function dist) p1 d_meas meas_dist cut_equal.
have dist0 x : 0 <= dist x.
  have [yes|no] := pselect (H x).
  - by rewrite /dist (@total_scalar_cutoff_on R X H d x yes); exact: d0.
  - by rewrite /dist (@total_scalar_cutoff_off R X H d x no).
have on_full := @menne_3_15_height_plane_full_fibre R n.+1 m Q T pi sigma projections
  mu A H a r S d distance graph.
have full t : 0 < t -> (psi ((proj @^-1` Y) `&` [set x | (t < dist x)%R]) <=
    (2*Q%:R : R)%:E * Leb (Y `&` [set y | (t < g y)%R]))%E.
  move=> _; apply: le_trans _ (coarea _ (fun y (hy : (Y `&` [set y | t < g y]) y) => hy.1)).
  apply: (measure_mono measure_mu)=> x [Hx [Yx tx]].
  change (is_true (t < dist x)) in tx.
  rewrite /dist (@total_scalar_cutoff_on R X H d x Hx) in tx.
  by have [Ax le] := on_full x Hx Yx; split=> //; split=> //; exact: lt_le_trans tx le.
have local c y t : 0 < t <= lambda/6*r -> (metric_closed_ball c t `&` Y) y ->
    let EE := metric_closed_ball c (5*t) `&` base in
    (forall x, EE (pi x) -> dist x <= 6*L*t+g y) /\
    (psi (proj @^-1` EE) <= (((Q%:R+1)*(12:R)^+n.+1)%:E) * Leb (metric_closed_ball c t))%E.
  move=> t_range y_in.
  have t0 := (andP t_range).1.
  have tau : 0 < 12*t <= lambda312*r.
    apply/andP; split; first by rewrite mulr_gt0 ?ltr0n.
    have t_le := (andP t_range).2.
    nra.
  have [height mass] := @menne_3_15_height_plane_cover R n.+1 m Q T pi sigma projections
    mu A H a r lambda L S d c y t measure_mu (ltac:(by rewrite (ltW (andP L_range).1) L1))
    t_range y_in distance point (fibre_mass y (12*t) y_in.2 tau).
  split=> // x projected; case: (pselect (H x))=> Hx.
  - by rewrite /dist (@total_scalar_cutoff_on R X H d x Hx); exact: height x Hx projected.
  - rewrite /dist (@total_scalar_cutoff_off R X H d x Hx).
    exact: addr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 6) (ltW (andP L_range).1)) (ltW t0)) (g0 y).
have normalize : lambda*r/6 = lambda/6*r by ring.
rewrite normalize in small.
have estimate := @menne_3_15_finite_height_of_half_ball_estimates R X n.+1 Q proj psi Y
  (pi a) r lambda L p dist g measure_psi finite_psi (ltn0Sn n) Q0 p1 r0 lambda_range L_range y_base
  meas_Y small lift_meas outside null_boundary meas_dist g_meas dist0 g0 g_diff full local.
have finite_defect : deficit \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_Leb _)).
  apply: le_lt_trans small _; by rewrite ltey.
have defectE := fineK finite_defect.
have defect0 : 0 <= fine deficit by rewrite -lee_fin defectE; exact: measure_nonnegative.
have Q1 : 1 <= (Q%:R : R) by rewrite ler1n.
split.
- rewrite norm_cut; apply: le_trans estimate _.
  have norm_g0 : (0 <= measure_lp_norm (measure_restrict Leb Y) Num.norm p (partial_function_total g))%E.
    exact: (@measure_lp_norm_nonnegative R Y0 R^o Num.norm (scalar_absolute_value_norm R)
      (measure_restrict Leb Y) p (total_scalar_function g) (measure_restrict_is_measure measure_Leb Y) p1 g_meas).
  have partial0 : (0 <= Gamma%:E * extended_positive_power deficit (p^-1+(n.+1%:R)^-1))%E.
    apply: mule_ge0; last exact: extended_positive_power_nonnegative.
    by rewrite lee_fin mulr_ge0 ?ler0n ?invr_ge0 ?real_power_nonnegative.
  rewrite (ge0_muleDr _ norm_g0 partial0) -defectE /extended_positive_power -!EFinM.
  apply: leeD; first exact: lexx.
  rewrite lee_fin.
  have factor : 0 <= (8*(12:R)^+n.+2)*omega_inv*real_power (fine deficit) (p^-1+(n.+1%:R)^-1).
    have vol0 : 0 <= (12:R)^+n.+2 by rewrite exprn_ge0 ?ler0n.
    have inv0 : 0 <= omega_inv by rewrite invr_ge0 real_power_nonnegative.
    exact: (mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 8) vol0) inv0) (real_power_nonnegative _ _)).
  have -> : (12:R)^+n.+2*Q%:R*(8*omega_inv*real_power (fine deficit) (p^-1+(n.+1%:R)^-1)) =
      (8*(12:R)^+n.+2)*omega_inv*real_power (fine deficit) (p^-1+(n.+1%:R)^-1)*Q%:R by ring.
  by move: (ler_wpM2l factor Q1); rewrite mulr1.
- move=> x Hx.
  have estimate_sup := @menne_3_15_6_plane_supremum R n m Q T pi sigma projections mu A H a r lambda L h S d
    r0 lambda_range L1 H_C meas_Y small distance point.
  have normalized : (deficit*(omega^-1)%:E)%E = (fine deficit/omega)%:E by rewrite -defectE -EFinM.
  have equiv : (2*real_power (fine deficit/omega) (n.+1%:R)^-1)%:E =
      (2%:E * extended_positive_power (deficit*(omega^-1)%:E) (n.+1%:R)^-1)%E.
    by rewrite normalized /extended_positive_power EFinM.
  rewrite -equiv; apply: le_trans _ estimate_sup.
  apply: extended_real_sup_upper; by exists x.
Qed.

End PlaneHeight.
