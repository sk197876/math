(** Menne (2012), Lemma 5.7(8), pp. 29 and 32–35.
    Apply the two inset-ball estimates to the weight on
    H in the specified subcylinder, using the full-fibre
    identities of 3.14 and the bound of Menne (2010), 3.12(1).
    The deficit and the comparison height use Lebesgue
    measure on the actual base ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom CoveringFamilyUP MetricClosedBalls MetricSetDistanceBasic RealMetricBackground LipschitzUP
  MetricDensities PartialFunctionUP MeasureSupport EuclideanLebesgueDimensions EuclideanBallVolume
  EuclideanClosedBallVolume MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  ContinuousBorelPreimages TopologicalBorel BorelRegularMeasureUP NormMetricScaleContinuity TotalScalarLpUP TotalScalarCutoff
  RealPower.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import MultiplePoints MatchingMetric ApproximationStatement.
From Menne2012 Require Import Lemma57Statement Lemma57Geometry ProjectionPairGeometry Approximation315Function
  Approximation315CoordinateSections Approximation315Height
  Lemma57HeightStatement Lemma57HeightLipschitz Lemma57ComparisonCylinder Lemma57HeightCoverGeometry
  Lemma57HeightCoverNorm HeightMeasurability HeightCarriedCutoff Lemma57HeightAllExponents.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonHeightEstimate.
Variables (R : realType) (m k Q : nat).
Local Notation IP k := (@euclidean_inner_productP R k).
Local Notation E := (R_n R (m+k)).
Local Notation X := (inner_metric_space (IP (m+k))).
Local Notation Y := (inner_metric_space (IP m)).
Local Notation Z := (inner_metric_space (IP k)).
Local Notation Real := (real_line_metric R).
Local Notation N := (inner_norm (IP (m+k))).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Variables (T : projection_grassmann R (m+k) m)
  (p : Hom E (R_n R m)) (q : Hom E (R_n R k)).
Local Notation Tm := (set_val T : Hom E E).
Local Notation proj := (p : X -> Y).
Variable mu : set X -> \bar R.
Variables (A H : set X) (r L lambda314 lambda312 : R) (h : \bar R).
Local Notation X1 := (menne2012_X1 mu p A r Q).
Local Notation Xs y := (menne_3_15_positive_fibre mu p A y).
Variable f : Y -> menne_multiple_point_space Z Q.

Theorem menne2012_5_7_8_of_fibre_estimates_on_subset (H0 : set X) :
  H0 `<=` H -> menne_3_14_projections T p q -> is_measure mu ->
  (forall B, borel_set B -> measure_measurable mu B) -> (mu H < +oo)%E ->
  (0 < m)%N -> (0 < Q)%N -> 0 < r -> 0 <= L <= 1 ->
  0 < lambda314 -> 0 < lambda312 ->
  measure_measurable Leb X1 -> is_metric_lipschitz_bound X1 f L ->
  (forall z, H z -> ((inner_norm (IP k) (q z))%:E <= h)%E) ->
  (forall z, A z -> measure_support mu z -> (0 < upper_metric_density m mu z)%E -> H z) ->
  [set (p z, q z) | z in H `&` (proj @^-1` X1)] = menne_qvalued_graph X1 f ->
  (forall x y, H x -> X1 y -> metric_closed_ball (p x : Y) (lambda314*r) y ->
    exists2 z, A z /\ p z = y &
      (exists a : nat, (0 < a)%N /\ partial_function_graph (metric_density m mu) z (a%:R)%:E) /\
      N ((z-x)-Tm (z-x)) <= L*N (Tm (z-x))) ->
  (forall B, B `<=` X1 -> (mu (H `&` (proj @^-1` B)) <= (2*Q%:R : R)%:E * Leb B)%E) ->
  mu (H `&` (proj @^-1` (closure X1 `\` X1))) = 0%E ->
  (forall y tau, X1 y -> 0 < tau <= lambda312*r ->
    (mu (\bigcup_(x in Xs y) metric_closed_ball x tau) <= ((Q%:R+1)*omega*tau^+m)%:E)%E) ->
  let lambda := Num.min 1 (Num.min lambda314 (lambda312/2)) in
  let epsilon := (1/2)*(lambda/6)^+m in
  exists (j : Hom (R_n R m) E) (jperp : Hom (R_n R k) E),
    (forall y, p (j y) = y) /\ (forall z, q (jperp z) = z) /\
    (forall x : X, j (p x)+jperp (q x) = x) /\ 0 < epsilon /\
    @menne2012_5_7_8_height_conclusion R m k Q T p q j X1 f mu H0 r L h jperp epsilon
      (@menne2012_5_7_8_height_constant R m).
Proof.
move=> H0_H projections measure_mu borel_mu finite_H m0 Q0 r0 L_range l314 l312 meas_X1 lip_f
  height_H pos_H graph near coarea boundary fibre_mass lambda epsilon.
have [L0 L1] := andP L_range.
have l0 : 0 < lambda by rewrite /lambda !lt_min ltr01 l314 divr_gt0 ?l312 ?ltr0n.
have l1 : lambda <= 1 by rewrite /lambda ge_min lexx.
have le314 : lambda <= lambda314 by rewrite /lambda !ge_min lexx !orbT.
have le312 : lambda <= lambda312/2 by rewrite /lambda !ge_min lexx !orbT.
have eps0 : 0 < epsilon by rewrite /epsilon mulr_gt0 ?exprn_gt0 ?divr_gt0 ?ltr0n.
have [j [jperp [pj [pk [qj [qk [nj [nk inverse]]]]]]]] :=
  @menne_3_14_coordinate_sections R m k T p q projections.
exists j, jperp; split=> //; split=> //; split=> //; split=> //.
move=> c rho P base F C E_psi defect cr rho0 rho_r small nonempty P_C transport d g distance comparison.
pose psi := measure_restrict mu E_psi.
pose nu := measure_restrict Leb F.
have coordinate x := @menne2012_5_7_8_cylinder_coordinates R m k T p q projections j pj qj c rho h x.
have project_C x : C x -> base (p x) by move/coordinate=> [].
have atoms := @menne2012_5_7_8_atoms_in_cylinder R m k Q T p q projections j jperp pj qj inverse
  c rho h X1 H f height_H graph.
have lip_F : is_metric_lipschitz_bound F f L.
  by split; first exact: L0; move=> y z [_ Fy] [_ Fz]; exact: lip_f.2 y z Fy Fz.
have [d_lip g_lip] := @menne2012_5_7_8_defined_heights_lipschitz R m k Q p q j jperp base F C P f L d g Q0
  (@menne2012_5_7_8_horizontal_distance R m k j jperp nj)
  (@menne2012_5_7_8_vertical_distance R m k j jperp nk)
  (@menne2012_5_7_8_distance_split R m k T p q projections) project_C atoms
  lip_F transport distance comparison.
split=> //.
have measure_Leb := @euclidean_lebesgue_is_measure R m.
have borel_Leb := @borel_regular_borel_measurable R Y Leb measure_Leb (euclidean_lebesgue_borel_regular R m).
have measure_psi := measure_restrict_is_measure measure_mu E_psi.
have measure_nu := measure_restrict_is_measure measure_Leb F.
have F_base : F `<=` base by move=> y [].
have psi_H : E_psi `<=` H by move=> x [Hx _]; exact: H0_H x Hx.
have finite_psi : (psi setT < +oo)%E.
  rewrite /psi /measure_restrict setIT; exact: le_lt_trans (measure_mono measure_mu psi_H) finite_H.
have finite_nu : (nu setT < +oo)%E.
  rewrite /nu /measure_restrict setIT.
  apply: le_lt_trans (measure_mono measure_Leb F_base) _.
  by rewrite euclidean_closed_ball_normalized_volume ?ltW // ltey.
have meas_F : measure_measurable Leb F.
  exact: (@measure_measurable_intersection R Y Leb measure_Leb base X1
    (borel_Leb _ (closed_borel_set (@metric_closed_ball_closed R Y c rho))) meas_X1).
have proj_cont : continuous proj.
  apply: (@metric_fixed_lipschitz_continuous R X Y _ 1 ler01)=> x y.
  by rewrite mul1r; exact: (menne_projection_distance projections x y).1.
have lift_meas B : borel_set B -> measure_measurable psi (proj @^-1` B).
  by move=> BB; apply: measure_restrict_measurable; exact: borel_mu _ (continuous_borel_preimage proj_cont BB).
have carried : measure_almost_everywhere psi E_psi.
  by rewrite /measure_almost_everywhere /psi /measure_restrict setICr (measure_empty measure_mu).
have outside : psi (~` (proj @^-1` base)) = 0%E.
  apply: (measure_null_subset measure_psi _ carried)=> x outside inside.
  exact: outside (project_C x inside.2).
have null_boundary : psi (proj @^-1` (closure F `\` F)) = 0%E.
  have F_X1 : F `<=` X1 by move=> y [].
  apply: (measure_null_subset measure_mu _ boundary)=> x [[Hx Cx] [clF not_F]]; split; first exact: H0_H x Hx.
  split; first exact: (closureS F_X1 clF).
  by move=> hy; apply: not_F; split; first exact: project_C x Cx.
have d_meas := @menne_height_restricted_lipschitz_measurable R X mu E_psi d (Num.sqrt 2)
  measure_mu borel_mu (sqrtr_ge0 _) (fun x y hx hy =>
    ltac:(rewrite -real_line_metric_distanceE; exact: d_lip.2 x y hx.2 hy.2)).
have g_meas := @menne_height_restricted_lipschitz_measurable R Y Leb F g (Num.sqrt 2*(1+L))
  measure_Leb borel_Leb (mulr_ge0 (sqrtr_ge0 _) (addr_ge0 ler01 L0))
  (fun x y hx hy => ltac:(rewrite -real_line_metric_distanceE; exact: g_lip.2 x y hx hy)).
have d_nonneg x : C x -> 0 <= d x.
  move=> Cx; have [height [set_distance ->]] := distance x Cx.
  exact: (@metric_set_distance_nonnegative R Z _ height set_distance (q x)).
have g_nonneg y : F y -> 0 <= g y.
  move=> Fy; have [_ [z atom <-]] := comparison y Fy.
  exact: d_nonneg _ (atoms y z Fy atom).
pose dc := total_scalar_cutoff E_psi d.
pose gc := total_scalar_cutoff F g.
have carried_F : measure_almost_everywhere nu F.
  by rewrite /measure_almost_everywhere /nu /measure_restrict setICr (measure_empty measure_Leb).
have [dc_meas [dc0 dc_norm]] :=
  @menne_height_carried_cutoff R X psi E_psi d measure_psi carried d_meas
    (fun x (hx : E_psi x) => d_nonneg x hx.2).
have [gc_meas [gc0 gc_norm]] :=
  @menne_height_carried_cutoff R Y nu F g measure_nu carried_F g_meas g_nonneg.
have on_d x : E_psi x -> dc x = d x := @total_scalar_cutoff_on R X E_psi d x.
have on_g y : F y -> gc y = g y := @total_scalar_cutoff_on R Y F g y.
have g_diff y z : F y -> F z -> gc y-gc z <= 4*mdist y z.
  move=> hy hz; rewrite (on_g y hy) (on_g z hz).
  have root2 : Num.sqrt (2:R) <= 2.
    have two : Num.sqrt ((2:R)^+2) = 2 by rewrite sqrtr_sqr ger0_norm ?ler0n.
    have squares : (2:R) <= (2:R)^+2 by rewrite expr2 -natrM ler_nat.
    by rewrite -[2 in leRHS]two ler_sqrt ?exprn_ge0 ?ler0n.
  have coefficient : Num.sqrt (2:R)*(1+L) <= 4.
    have L2 : 1+L <= 2 by lra.
    have step := ler_pM (sqrtr_ge0 (2:R)) (addr_ge0 ler01 L0) root2 L2.
    by move: step; rewrite -natrM.
  apply: le_trans (ler_norm _) _.
  rewrite -real_line_metric_distanceE.
  exact: le_trans (g_lip.2 y z hy hz) (ler_wpM2r (mdist_ge0 _ _) coefficient).
have on_graph := @menne2012_5_7_8_graph_height R m k Q T p q j jperp inverse
  c rho h X1 H f d g graph comparison.
have full (s : R) : 0 < s ->
    (psi ((proj @^-1` F) `&` [set x | (s < dc x)%R]) <= (2*Q%:R : R)%:E *
      Leb (F `&` [set y | (s < gc y)%R]))%E.
  move=> _; apply: le_trans _ (coarea _ (fun y (hy : (F `&` [set y | s < gc y]) y) => hy.1.2)).
  apply: (measure_mono measure_mu)=> x [Hx [Fx high]]; split; first exact: psi_H x Hx.
  split=> //; change (is_true (s < dc x)) in high.
  rewrite (on_d x Hx) in high.
  change (is_true (s < gc (p x))); rewrite (on_g _ Fx).
  exact: lt_le_trans high (on_graph x (conj (psi_H x Hx) Hx.2) Fx).
have local c' y t : 0 < t <= lambda/6*rho -> (metric_closed_ball c' t `&` F) y ->
    let EE := metric_closed_ball c' (5*t) `&` base in
    (forall x, EE (p x) -> dc x <= 24*t+gc y) /\
    (psi (proj @^-1` EE) <= (((Q%:R+1)*(12:R)^+m)%:E) * Leb (metric_closed_ball c' t))%E.
  move=> /andP [t0 t_le] y_in.
  have Fy := y_in.2.
  have rho_le : rho <= r by have := inner_norm_nonnegative (IP m) c; lra.
  have near_scale : lambda*rho <= lambda314*r.
    exact: (ler_pM (ltW l0) (ltW rho0) le314 rho_le).
  have tau : 0 < 12*t <= lambda312*r.
    apply/andP; split; first by rewrite mulr_gt0 ?ltr0n.
    have first : 12*t <= 2*(lambda*rho) by nra.
    apply: le_trans first _.
    have second : 2*lambda <= lambda312.
      by move: le312; rewrite ler_pdivlMr ?ltr0n // mulrC.
    by rewrite mulrA; exact: (ler_pM (mulr_ge0 (ler0n R 2) (ltW l0)) (ltW rho0) second rho_le).
  have fibre_info z : Xs y z -> C z /\ p z = y /\ d z <= g y.
    move=> [[Az pz] upper].
    have Hz := pos_H z Az (menne_upper_density_support measure_mu upper) upper.
    have Cz : C z.
      apply/coordinate; split.
      - by rewrite pz; exact: Fy.1.
      - exact: height_H z Hz.
    have Fz : F (p z) by rewrite pz.
    split=> //; split=> //.
    by rewrite -pz; exact: on_graph z (conj Hz Cz) Fz.
  have nearby x : E_psi x -> mdist (p x : Y) y <= lambda*rho ->
      exists2 z, Xs y z & N ((z-x)-Tm (z-x)) <= L*N (Tm (z-x)).
    move=> Hx close.
    have [z [Az pz] [[a [a0 den]] flat]] := near x y (psi_H x Hx) Fy.2 (le_trans close near_scale).
    exists z=> //; split; first by split.
    have [upper _] := (@metric_density_graph R X m mu z (a%:R)%:E).1 den.
    by change (0 < upper_metric_density m mu z)%E; rewrite upper lte_fin ltr0n.
  have [local_height local_mass] :=
    @menne2012_5_7_8_enlarged_ball R m k Q T p q projections mu C E_psi F
      (fun z => Xs z) c c' y rho t lambda L d g
      measure_mu (fun _ hx => hx.2) L_range t0 (ltac:(by nra)) y_in fibre_info nearby d_lip
      (fibre_mass y (12*t) Fy.2 tau).
  split; last exact: local_mass.
  move=> x projected; rewrite (on_g y Fy).
  case: (pselect (E_psi x))=> yes.
  - by rewrite (on_d x yes); exact: (local_height x (conj yes projected)).
  - rewrite /dc (@total_scalar_cutoff_off R X E_psi d x yes).
    exact: addr_ge0 (mulr_ge0 (ler0n R 24) (ltW t0)) (g_nonneg y Fy).
have defect_E : defect = Leb (base `\` F).
  congr Leb; apply/seteqP; split=> y [hy not_y]; split=> //.
  - by move=> [_ hy1]; exact: not_y hy1.
  - by move=> hy1; exact: not_y (conj hy hy1).
have small' : (defect <= ((1/2)*omega*(lambda/6*rho)^+m)%:E)%E.
  have volume_factor : epsilon*omega*rho^+m = (1/2)*omega*(lambda/6*rho)^+m.
    by rewrite /epsilon [(lambda/6*rho)^+m]exprMn; ring.
  by rewrite -volume_factor.
have delta_finite : defect \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_Leb _)).
  apply: le_lt_trans small' _; by rewrite ltey.
have deltaE := fineK delta_finite.
have delta0 : (0 : R) <= fine defect by rewrite -lee_fin deltaE; exact: measure_nonnegative.
have finite_bounds ep : 1 <= ep ->
    (total_scalar_lp_norm psi ep%:E dc <= (@menne2012_5_7_8_height_constant R m*Q%:R)%:E *
      (total_scalar_lp_norm nu ep%:E gc + (real_power (fine defect) (ep^-1+(m%:R)^-1))%:E))%E.
  move=> ep1; rewrite defect_E.
  exact: (@menne2012_5_7_8_finite_of_half_ball_estimates R X m Q proj psi F c rho lambda ep dc gc
    measure_psi finite_psi m0 Q0 ep1 rho0 (ltac:(by rewrite l0 l1)) F_base meas_F
    (ltac:(by rewrite -defect_E)) lift_meas outside null_boundary dc_meas gc_meas dc0 gc0 g_diff full local).
have [M M0 bounded] : exists2 M, 0 <= M & measure_almost_everywhere nu [set y | 0 <= gc y <= M].
  case: (pselect (exists y, F y))=> [[y Fy]|empty].
  - exists (gc y+8*rho); first exact: addr_ge0 (gc0 y) (mulr_ge0 (ler0n R 8) (ltW rho0)).
    apply: (measure_almost_everywhere_mono measure_nu _ carried_F)=> z Fz.
    apply/andP; split; first exact: gc0.
    have diff := g_diff z y Fz Fy.
    have zy := metric_triangle z c y.
    rewrite [mdist z c]metric_sym in zy.
    have cz : mdist c z <= rho := Fz.1.
    have cy : mdist c y <= rho := Fy.1.
    nra.
  - exists 0; first exact: lexx.
    by apply: (measure_almost_everywhere_mono measure_nu _ carried_F)=> y Fy; exfalso; apply: empty; exists y.
move=> ep ep1; rewrite (dc_norm ep ep1) (gc_norm ep ep1) -{1}deltaE.
apply: (@menne2012_5_7_8_all_of_finite R X Y psi nu dc gc _ (fine defect) (m%:R)^-1 M
  measure_psi measure_nu _ delta0 _ dc_meas gc_meas finite_nu M0 bounded gc0 finite_bounds ep ep1).
- by rewrite mulr_gt0 ?menne2012_5_7_8_height_constant_positive ?ltr0n.
- by rewrite invr_gt0 ltr0n.
Qed.

Theorem menne2012_5_7_8_of_fibre_estimates :
  menne_3_14_projections T p q -> is_measure mu ->
  (forall B, borel_set B -> measure_measurable mu B) -> (mu H < +oo)%E ->
  (0 < m)%N -> (0 < Q)%N -> 0 < r -> 0 <= L <= 1 ->
  0 < lambda314 -> 0 < lambda312 ->
  measure_measurable Leb X1 -> is_metric_lipschitz_bound X1 f L ->
  (forall z, H z -> ((inner_norm (IP k) (q z))%:E <= h)%E) ->
  (forall z, A z -> measure_support mu z -> (0 < upper_metric_density m mu z)%E -> H z) ->
  [set (p z, q z) | z in H `&` (proj @^-1` X1)] = menne_qvalued_graph X1 f ->
  (forall x y, H x -> X1 y -> metric_closed_ball (p x : Y) (lambda314*r) y ->
    exists2 z, A z /\ p z = y &
      (exists a : nat, (0 < a)%N /\ partial_function_graph (metric_density m mu) z (a%:R)%:E) /\
      N ((z-x)-Tm (z-x)) <= L*N (Tm (z-x))) ->
  (forall B, B `<=` X1 -> (mu (H `&` (proj @^-1` B)) <= (2*Q%:R : R)%:E * Leb B)%E) ->
  mu (H `&` (proj @^-1` (closure X1 `\` X1))) = 0%E ->
  (forall y tau, X1 y -> 0 < tau <= lambda312*r ->
    (mu (\bigcup_(x in Xs y) metric_closed_ball x tau) <= ((Q%:R+1)*omega*tau^+m)%:E)%E) ->
  let lambda := Num.min 1 (Num.min lambda314 (lambda312/2)) in
  let epsilon := (1/2)*(lambda/6)^+m in
  exists (j : Hom (R_n R m) E) (jperp : Hom (R_n R k) E),
    (forall y, p (j y) = y) /\ (forall z, q (jperp z) = z) /\
    (forall x : X, j (p x)+jperp (q x) = x) /\ 0 < epsilon /\
    @menne2012_5_7_8_height_conclusion R m k Q T p q j X1 f mu H r L h jperp epsilon
      (@menne2012_5_7_8_height_constant R m).
Proof. exact: (@menne2012_5_7_8_of_fibre_estimates_on_subset H (fun _ Hx => Hx)). Qed.

End ComparisonHeightEstimate.
