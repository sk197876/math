(** Allard and Almgren (1976), proof of 3(2)–(4), p. 90.
    Allard (1972), 4.10(2) gives Radon first variation for almost
    every positive-radius open-ball cut of a stationary varifold. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology cardinality set_interval ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm CoveringFamilyUP MetricClosedBalls
  SubmanifoldCompactChartExistence Hom MetricSubsetBackground RealMetricBackground LebesgueScalarMeasure
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic RadonMeasureUP NonnegativeSum NonnegativeSumCountable.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation AllardFirstVariationFunctional
  AllardWholeSpaceVarifold AllardSliceVariationStatement AllardSliceVariation.
From Allard1976 Require Import SphericalCutSupport SphericalSliceLevel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SphericalCutRegularRadii.
Variables (R : realType) (n : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation S := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n 1).
Local Notation pi := (@grassmann_bundle_point R n 1).
Local Notation Loc := (@metric_subset R GB (pi @^-1` [set : X])).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Variables (V : set GB -> \bar R) (a : X).
Local Notation B r := (@metric_open_ball R X a r).
Local Notation C r := (@metric_closed_ball R X a r).
Local Notation cut r := (measure_restrict V (pi @^-1` B r)).
Local Notation variation r := (total_first_variation (cut r)).
Local Notation W := (@allard_whole_space_varifold R n 1 V).
Local Notation f := (@allard_almgren_radial_level R n a).
Local Notation localcut t := (@allard_superlevel_varifold R n 1 setT W f t).
Local Notation eta W := (@allard_local_total_first_variation R n 1 setT W).

Local Lemma allard_almgren_superlevel_is_ball_cut r :
  0 < r -> localcut (-(r^+2)) = @allard_whole_space_varifold R n 1 (cut r).
Proof.
move=> r0; apply: funext=> A.
rewrite /allard_superlevel_varifold /measure_restrict !allard_whole_space_varifold_value /measure_restrict.
congr (V _).
have level_on_ball z : -(r^+2) < f z <-> B r z.
  rewrite /allard_almgren_radial_level ltrN2 /metric_open_ball /mkset metric_sym inner_metric_distanceE.
  by rewrite (ltr_sqr (inner_norm_nonnegative IP _) (ltW r0)).
apply/seteqP; split=> z.
- move=> [w [level wA] <-]; split; first exact: (level_on_ball (set_val w).1).1 level.
  by exists w.
move=> [zB [w wA wz]]; exists w=> //; split=> //.
by apply/(level_on_ball (set_val w).1); rewrite wz.
Qed.

Theorem allard_almgren_3_radon_spherical_cuts_on_interval_of_finite_variation c b :
  0 < c -> c < b -> is_varifold V ->
  (total_first_variation V setT < +oo)%E -> total_first_variation V (B b)=0%E ->
  measure_almost_everywhere_on Leb `]c,b[ [set r : S | is_radon_measure (variation r)].
Proof.
move=> c0 cb is_V finite_V stationary.
have is_W := allard_whole_space_varifold_radon is_V.
have eta_measure := allard_local_total_first_variation_is_measure is_W.
have eta_finite_whole : (eta W setT < +oo)%E.
  by rewrite (@allard_whole_space_variation_open R n 1 V setT is_V openT).
have eta_finite K : compact K -> K `<=` setT -> (eta W K < +oo)%E.
  move=> _ incl; exact: le_lt_trans (measure_mono eta_measure incl) eta_finite_whole.
have [f_cont [f_smooth [D [grad [actual field]]]]] := @allard_almgren_3_radial_level_data R n a.
have b0 := ltW (lt_trans c0 cb).
have interval : -(b^+2) < -(c^+2) by rewrite ltrN2 (ltr_sqr (ltW c0) b0).
pose good t := forall K : set X, compact K -> K `<=` setT -> (eta (localcut t) K < +oo)%E.
pose bad := `]-(b^+2),-(c^+2)[ `\` [set t : S | good t].
have [valid _] := (@allard_4_10_2 R n 1) setT W _ _ f setT D grad openT is_W eta_finite interval
  (fun x _ => f_cont x) openT (subsetT _) (subsetT _) f_smooth (fun x _ => actual x) (fun x _ => field x).
have null : Leb bad=0%E := valid.
have null_radii := @allard_almgren_3_radial_level_preimage_null R c bad c0 null.
apply: (@measure_null_subset R S Leb LM _ _ _ null_radii).
move=> r [in_range fails].
have /andP[cr rb] : c < r < b by move: in_range; rewrite set_itvoo.
have r0 := lt_trans c0 cr.
split; first exact cr.
split.
- rewrite set_itvoo; change (-(b^+2) < -(r^+2) < -(c^+2)).
  by rewrite !ltrN2 (ltr_sqr (ltW r0) b0) (ltr_sqr (ltW c0) (ltW r0)) rb cr.
move=> regular.
apply: fails.
have still : total_first_variation V (B r)=0%E.
  apply: (@measure_null_subset R X (total_first_variation V) (total_first_variation_is_measure is_V) _ (B b) _ stationary).
  move=> x close_x; exact: lt_trans close_x rb.
have [is_cut _] := @allard_almgren_3_spherical_cut_support R n V a r is_V still.
apply: (@allard_almgren_3_spherical_cut_radon_of_local_finiteness R n V a r (r+1) _ is_V still).
- by rewrite ltrDl.
have regular_value : (eta (localcut (-(r^+2))) (C (r+1)) < +oo)%E.
  exact: (regular (C (r+1)) (@euclidean_inner_closed_ball_compact R n a (r+1)) (subsetT _)).
rewrite (@allard_almgren_superlevel_is_ball_cut r r0) in regular_value.
have measure_cut := allard_local_total_first_variation_is_measure (allard_whole_space_varifold_radon is_cut).
have enclosing : B (r+1) `<=` C (r+1) by move=> x near; exact: ltW near.
rewrite -(@allard_whole_space_variation_open R n 1 (cut r) (B (r+1)) is_cut (metric_open_ball_open a (r+1))).
exact: le_lt_trans (measure_mono measure_cut enclosing) regular_value.
Qed.

Theorem allard_almgren_3_radon_spherical_cuts_of_finite_variation b :
  0 < b -> is_varifold V ->
  (total_first_variation V setT < +oo)%E -> total_first_variation V (B b)=0%E ->
  measure_almost_everywhere_on Leb `]0,b[ [set r : S | is_radon_measure (variation r)].
Proof.
move=> b0 is_V finite_V stationary.
pose regular := [set r : S | is_radon_measure (variation r)].
pose c j := b/(j.+2%:R).
pose bad j := `]c j,b[ `\` regular.
pose family := bad @` (setT : set nat).
have c_range j : 0 < c j < b.
  apply/andP; split; first by rewrite divr_gt0 ?ltr0n.
  rewrite /c ltr_pdivrMr ?ltr0n // -[b in b < _]mulr1.
  by rewrite ltr_pM2l // ltr1n.
have null j : Leb (bad j)=0%E.
  by have [positive below] := andP (c_range j);
    exact: (@allard_almgren_3_radon_spherical_cuts_on_interval_of_finite_variation
      (c j) b positive below is_V finite_V stationary).
have countable_family : countable family.
  exact: (card_le_trans (card_image_le _ _) (countableP _)).
have cover : `]0,b[ `\` regular `<=` \bigcup_(E in family) E.
  move=> r [in_range excluded].
  have /andP[r0 rb] : 0 < r < b by move: in_range; rewrite set_itvoo.
  pose j := Num.bound (b/r).
  have above : b/r < j%:R by apply: archi_boundP; exact: divr_ge0 (ltW b0) (ltW r0).
  have below : c j < r.
    rewrite /c ltr_pdivrMr ?ltr0n //.
    have high : b/r < (j.+2%:R : R).
      apply: lt_le_trans above _.
      by rewrite ler_nat; exact: (leq_trans (leqnSn j) (leqnSn j.+1)).
    by move: high; rewrite ltr_pdivrMr // mulrC.
  exists (bad j); first by exists j.
  split; last exact excluded.
  by rewrite set_itvoo; change (c j < r < b); rewrite below rb.
apply/eqP; rewrite eq_le (measure_nonnegative LM) andbT.
apply: le_trans (measure_countable_cover LM countable_family cover) _.
by rewrite nonnegative_sum_zero //; move=> E [j _ <-]; exact: null j.
Qed.

Theorem allard_almgren_3_radon_spherical_cuts_on_interval c b :
  0 < c -> c < b -> is_varifold V -> total_first_variation V setT = 0%E ->
  measure_almost_everywhere_on Leb `]c,b[ [set r : S | is_radon_measure (variation r)].
Proof.
move=> c0 cb is_V stationary.
have finite_V : (total_first_variation V setT < +oo)%E by rewrite stationary ltey.
have still := @measure_null_subset R X (total_first_variation V)
  (total_first_variation_is_measure is_V) (B b) setT (subsetT _) stationary.
exact: (@allard_almgren_3_radon_spherical_cuts_on_interval_of_finite_variation c b c0 cb is_V finite_V still).
Qed.

Theorem allard_almgren_3_radon_spherical_cuts b :
  0 < b -> is_varifold V -> total_first_variation V setT = 0%E ->
  measure_almost_everywhere_on Leb `]0,b[ [set r : S | is_radon_measure (variation r)].
Proof.
move=> b0 is_V stationary.
have finite_V : (total_first_variation V setT < +oo)%E by rewrite stationary ltey.
have still := @measure_null_subset R X (total_first_variation V)
  (total_first_variation_is_measure is_V) (B b) setT (subsetT _) stationary.
exact: (@allard_almgren_3_radon_spherical_cuts_of_finite_variation b b0 is_V finite_V still).
Qed.

End SphericalCutRegularRadii.
