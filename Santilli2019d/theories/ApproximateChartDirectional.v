(** Santilli (2019), Remark 3.16 and Definition 3.19. A
    differentiable bi-Lipschitz chart at a full-density
    preimage gives the lower approximate tangent bounds.
    The source ball is centred at the corresponding scaled
    direction and its missing mass is controlled at the
    original centre. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  CoveringFamilyUP
  Hom Bilinear NormDifferentialUP EuclideanLebesgueDimensions EuclideanBallVolume EuclideanClosedBallVolume
  PartialFunctionUP CenteredBallRelations MeasureSetDensity MeasureUP MeasureBasic MeasureSplit MeasureRestriction
  MetricClosedBalls MetricDensityZeroPowerMass EuclideanMetricZeroDensity
  MetricBiLipschitzUP MetricBiLipschitzHausdorff HausdorffMeasure EuclideanHausdorffLebesgue.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximateChartDirectional.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation B := (@metric_closed_ball R X).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation alpha := (@euclidean_unit_ball_volume R m).
Variables (K : set X) (a : X).
Local Notation density := (@measure_set_density R X Leb (@centered_closed_ball_relation R X)).

Lemma santilli_3_16_shifted_source_ball_mass (v : X) (b : R) :
  0 < b -> partial_function_graph (density (~` K)) a 0%E ->
  exists d : R, 0 < d /\ forall r, 0 < r <= d ->
  (((alpha*b^+m/2)*r^+m)%:E <= Leb (K `&` B (a+r*:v)%R (b*r)%R))%E.
Proof.
move=> b0 full_K.
have measure_Leb := @euclidean_lebesgue_is_measure R m.
have density_zero := @euclidean_relative_zero_metric_zero_density R m (~` K) a full_K.
pose A := alpha*b^+m/2.
pose D := N v+b.
have alpha0 := (@euclidean_unit_ball_volumeE R m).2.
have A0 : 0 < A by rewrite /A divr_gt0 ?mulr_gt0 ?exprn_gt0 ?ltr0n.
have D0 : 0 < D.
  have compare : b <= D by rewrite /D lerDr inner_norm_nonnegative.
  exact: lt_le_trans b0 compare.
have error0 : 0 < A/(D^+m) by rewrite divr_gt0 ?exprn_gt0.
have [d [d0 small]] := @metric_zero_density_small_power_mass R X m Leb (~` K) a measure_Leb density_zero _ error0.
exists (d/D); split; first by rewrite divr_gt0.
move=> r /andP[r0 r_le].
pose T := B (a+r*:v) (b*r).
have t0 : 0 < b*r := mulr_gt0 b0 r0.
have ball_volume : Leb T = (alpha*(b*r)^+m)%:E.
  exact: (@euclidean_closed_ball_normalized_volume R m (a+r*:v) (b*r) (ltW t0)).
have within : T `<=` B a (D*r).
  move=> x near.
  have centre : mdist a (a+r*:v) = r*N v.
    have same : a-(a+r*:v) = -(r*:v) by rewrite opprD addrA subrr add0r.
    by rewrite inner_metric_distanceE same inner_normN inner_normZ (gtr0_norm r0).
  apply: le_trans (metric_triangle a (a+r*:v) x) _.
  rewrite centre /D mulrDl (mulrC (N v) r) lerD2l.
  exact near.
have Dr : 0 < D*r <= d.
  apply/andP; split; first exact: mulr_gt0 D0 r0.
  have compare := @ler_wpM2l R D (ltW D0) _ _ r_le.
  have total : D*(d/D)=d by rewrite mulrCA mulfV ?gt_eqF // mulr1.
  by rewrite total in compare.
have missing : (Leb ((~` K) `&` T) <= (A*r^+m)%:E)%E.
  have include_ball : (~` K) `&` T `<=` (~` K) `&` B a (D*r).
    by move=> x [not_K in_ball]; split; last exact: within x in_ball.
  apply: le_trans (@measure_mono R X Leb measure_Leb _ _ include_ball) _.
  have h := small (D*r) Dr.
  have factor : A/(D^+m)*(D*r)^+m = A*r^+m.
    rewrite exprMn; field; by rewrite gt_eqF ?exprn_gt0.
  by rewrite factor in h.
have cover : (Leb T <= Leb (K `&` T)+Leb ((~` K) `&` T))%E.
  apply: (measure_binary_cover measure_Leb _)=> x Tx.
  by case: (pselect (K x))=> Kx; [left|right]; split.
have mass := le_trans cover (leeD (lexx _) missing).
have small_mass : (Leb (K `&` T) < +oo)%E.
  have included : K `&` T `<=` T by move=> x [_ inside].
  apply: le_lt_trans (@measure_mono R X Leb measure_Leb _ _ included) _.
  by rewrite ball_volume ltry.
have finite : Leb (K `&` T) \is a fin_num by rewrite ge0_fin_numE ?measure_nonnegative.
rewrite ball_volume -(fineK finite) -EFinD lee_fin in mass.
rewrite -(fineK finite) lee_fin.
have same : alpha*(b*r)^+m = (A*r^+m)+(A*r^+m).
  rewrite /A exprMn; field; by rewrite ?pnatr_eq0.
by rewrite same lerD2r in mass.
Qed.

End ApproximateChartDirectional.

Section ApproximateChartImageDirection.
Variables (R : realType) (m n : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation H d := (@hausdorff_measure R (X d) m).
Local Notation B d := (@metric_closed_ball R (X d)).
Local Notation U d := (@metric_open_ball R (X d)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation density := (@measure_set_density R (X m) Leb (@centered_closed_ball_relation R (X m))).
Local Notation alpha := (@euclidean_unit_ball_volume R m).
Variables (K : set (X m)) (A : set (X n)) (a h : X m) (f : X m -> X n).
Variables (L : Hom (R_n R m) (R_n R n)) (lambda : R).

Theorem santilli_3_16_chart_direction_lower_mass :
  0 < lambda -> is_metric_bilipschitz_bound K f lambda -> f @` K `<=` A ->
  has_norm_differential (N m) (N n) setT f a L ->
  partial_function_graph (density (~` K)) a 0%E ->
  forall e, 0 < e -> exists delta c : R, 0 < delta /\ 0 < c /\
  forall r, 0 < r <= delta -> ((c*r^+m)%:E <= H n (A `&` U n (f a+r*:L h)%R (e*r)%R))%E.
Proof.
move=> lambda0 bilip image differentiable full_K e e0.
have [C [C0 bound_L]] := norm_differential_bounded differentiable.
pose b := e/(4*(C+1)).
have four0 := @ltr0n R 4.
have slack t : 0 <= t -> 0 < 4*(t+1) /\ t*(e/(4*(t+1))) <= e/4.
  move=> t0.
  have one : 1 <= t+1 by rewrite lerDr.
  have dt0 := lt_le_trans ltr01 one.
  have pos : 0 < 4*(t+1) := mulr_gt0 four0 dt0.
  split; first exact pos.
  rewrite mulrA ler_pdivrMr //.
  have identity : e/4*(4*(t+1)) = e*(t+1) by field; rewrite ?pnatr_eq0.
  by rewrite identity (mulrC t e) ler_pM2l // lerDl ler01.
have b0 : 0 < b := divr_gt0 e0 (slack C C0).1.
have Cb : C*b <= e/4 := (slack C C0).2.
pose D := N m h+b.
have D0 : 0 < D.
  have compare : b <= D by rewrite /D lerDr inner_norm_nonnegative.
  exact: lt_le_trans b0 compare.
pose eta := e/(4*(D+1)).
have eta0 : 0 < eta := divr_gt0 e0 (slack D (ltW D0)).1.
have eta_D : eta*D <= e/4 by rewrite mulrC; exact: (slack D (ltW D0)).2.
have [d [d0 remainder]] := norm_differential_remainder differentiable eta0.
have [delta [delta0 mass]] := @santilli_3_16_shifted_source_ball_mass R m K a h b b0 full_K.
pose scale := Num.min delta (d/(D+1)).
have large_D0 : 0 < D+1 := addr_gt0 D0 ltr01.
have scale0 : 0 < scale by rewrite /scale lt_min delta0 divr_gt0.
have lambda_power0 : 0 < lambda^+m := exprn_gt0 m lambda0.
pose c := (lambda^+m)^-1*(alpha*b^+m/2).
have inv_lambda0 : 0 < (lambda^+m)^-1 by rewrite invr_gt0.
have alpha0 := (@euclidean_unit_ball_volumeE R m).2.
have half0 : 0 < alpha*b^+m/2 := divr_gt0 (mulr_gt0 alpha0 (exprn_gt0 m b0)) (ltr0n R 2).
have c0 : 0 < c := mulr_gt0 inv_lambda0 half0.
exists scale,c; split=> //; split=> //.
move=> r /andP[r0 r_scale].
have [r_delta r_diff] : r <= delta /\ r <= d/(D+1).
  by move: r_scale; rewrite /scale le_min=> /andP[].
have Dr : D*r < d.
  have compare := @ler_wpM2l R (D+1) (ltW large_D0) _ _ r_diff.
  have product : (D+1)*(d/(D+1))=d by rewrite mulrCA mulfV ?gt_eqF // mulr1.
  have large : (D+1)*r <= d by rewrite product in compare.
  apply: lt_le_trans _ large.
  by rewrite ltr_pM2r // ltrDl ltr01.
pose S := K `&` B m (a+r*:h) (b*r).
have first_mass := mass r (andb_true_intro (conj r0 r_delta)).
have image_inside : f @` S `<=` A `&` U n (f a+r*:L h) (e*r).
  move=> y [x [Kx close] <-]; split.
  - by apply: image; exists x.
  have near : N m (x-a-r*:h) <= b*r.
    move: close; rewrite /metric_closed_ball /mkset inner_metric_distanceE -opprB inner_normN.
    by rewrite opprD addrA.
  have perturb : N m (x-a) <= D*r.
    have split_x := inner_norm_triangle (IP m) (x-a-r*:h) (r*:h).
    rewrite subrK inner_normZ (gtr0_norm r0) in split_x.
    apply: le_trans split_x _.
    by rewrite /D mulrDl (mulrC (N m h) r) (addrC (r*N m h)) lerD2r.
  have rem := remainder (x-a) Logic.I (le_lt_trans perturb Dr).
  have offset : a+(x-a)=x by rewrite addrC subrK.
  rewrite offset in rem.
  have linear := bound_L (x-a-r*:h).
  rewrite (linB (hom_linear L)) (linZ (hom_linear L)) in linear.
  have identity : f x-(f a+r*:L h) = (f x-f a-L (x-a))+(L (x-a)-r*:L h).
    by rewrite [RHS]addrA subrK opprD addrA.
  rewrite /metric_open_ball /mkset inner_metric_distanceE -opprB inner_normN identity.
  apply: le_lt_trans (inner_norm_triangle (IP n) _ _) _.
  have rem_cap : N n (f x-f a-L (x-a)) <= (e/4)*r.
    apply: le_trans rem _.
    apply: le_trans (@ler_wpM2l R eta (ltW eta0) _ _ perturb) _.
    by rewrite mulrA; exact: (@ler_wpM2r R r (ltW r0) _ _ eta_D).
  have lin_cap : N n (L (x-a)-r*:L h) <= (e/4)*r.
    apply: le_trans linear _.
    apply: le_trans (@ler_wpM2l R C C0 _ _ near) _.
    by rewrite mulrA; exact: (@ler_wpM2r R r (ltW r0) _ _ Cb).
  apply: le_lt_trans (lerD rem_cap lin_cap) _.
  have half : (e/4)*r+(e/4)*r = (e/2)*r by field; by rewrite ?pnatr_eq0.
  by rewrite half ltr_pM2r // ltr_pdivrMr // -[ltLHS]mulr1 ltr_pM2l // ltr1n.
have subset_K : S `<=` K by move=> x [Kx _].
have source_image := (@metric_bilipschitz_hausdorff_bounds R (X m) (X n) K f lambda a m S bilip subset_K).2.
have source_eq : H m S = Leb S := (@euclidean_hausdorff_spherical_lebesgue R m S).1.
rewrite source_eq in source_image.
have measure_H := @hausdorff_measure_is_measure R (X n) m.
have power0 : (0 <= (lambda^+m)%:E)%E by exact: ltW lambda_power0.
have bound := le_trans first_mass (le_trans source_image
  (lee_wpmul2l power0 (measure_mono measure_H image_inside))).
have inverse0 : (0 <= ((lambda^+m)^-1)%:E)%E by rewrite lee_fin invr_ge0 ltW.
have scaled := lee_wpmul2l inverse0 bound.
rewrite !muleA -!EFinM mulVf ?gt_eqF // mul1e in scaled.
have coefficient : (lambda^+m)^-1*(alpha*b^+m/2*r^+m) = c*r^+m.
  by rewrite /c mulrA.
by rewrite coefficient in scaled.
Qed.

End ApproximateChartImageDirection.
