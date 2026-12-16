(** Allard and Almgren (1976), 3(2)--(4), p. 90. The spherical
    restrictions of a locally stationary varifold can be taken
    inside relatively compact balls. A regular restriction has
    finite total first variation, supported on its cut sphere. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology cardinality set_interval ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm CoveringFamilyUP
  MetricClosedBalls SubmanifoldCompactChartExistence HilbertFormCompactness Hom MetricSubsetBackground RealMetricBackground
  LebesgueScalarMeasure MeasureUP MeasureBasic MeasureSplit MeasurePushforward MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureSupport RadonMeasureUP NormRegularity NormRegularityOperations NormDifferentialUP NormDifferentialLocal NormClassOneUP RealNormUP
  EuclideanPartitionOverlapNeighborhood.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardFirstVariationFunctional AllardFirstVariationLocality AllardSliceVariationStatement AllardSliceVariation
  AllardSplittingLocal AllardBesicovitchMeasures.
From Allard1976 Require Import SphericalCutSupport SphericalSliceLevel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SphericalCutLocalCore.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GN := (inner_norm_real_norm IP).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation regularity := (@norm_class_all_orders R E R^o N (fun t : R^o => `|t|) GN GS).
Local Notation S := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n 1).
Local Notation pi := (@grassmann_bundle_point R n 1).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variables (V : set L -> \bar R) (a : X).
Local Notation B r := (@metric_open_ball R X a r).
Local Notation C r := (@metric_closed_ball R X a r).
Local Notation f := (@allard_almgren_radial_level R n a).
Local Notation localcut t := (@allard_superlevel_varifold R n 1 U V f t).
Local Notation eta W := (@allard_local_total_first_variation R n 1 U W).
Local Notation ambient W := (@allard_local_to_ambient R n 1 U W).
Local Notation core W K := (@allard_local_base_cut R n 1 U W K).
Local Notation cut r := (measure_restrict (ambient V) (pi @^-1` B r)).

Theorem allard_almgren_3_finite_spherical_cuts_in_local_domain c b d :
  open U -> @allard_local_varifold R n 1 U V -> eta V U=0%E ->
  0 < c -> c < b -> b < d -> C d `<=` U ->
  measure_almost_everywhere_on Leb `]c,b[ [set r : S |
    is_varifold (cut r) /\ (varifold_weight (cut r) setT < +oo)%E /\
    (total_first_variation (cut r) setT < +oo)%E /\ total_first_variation (cut r) (B r)=0%E].
Proof.
move=> open_U is_V stationary c0 cb bd d_U.
have eta_measure := allard_local_total_first_variation_is_measure is_V.
have eta_finite K : compact K -> K `<=` U -> (eta V K < +oo)%E.
  move=> _ incl; apply: le_lt_trans (measure_mono eta_measure incl) _.
  by rewrite stationary ltey.
have U_interior : forall x, U x -> norm_domain_interior N U x.
  exact: inner_open_norm_domain open_U.
have [f_cont [f_smooth [D [grad [actual field]]]]] := @allard_almgren_3_radial_level_data R n a.
have smooth_U : regularity U f.
  move=> j; exact: (@norm_class_open_restriction R E R^o N _ GN GS setT U f j
    (subsetT _) U_interior (f_smooth j)).
have actual_U x : U x -> has_norm_differential N (fun t : R^o => `|t|) U f x (D x).
  move=> Ux; exact: (@norm_differential_restrict R E R^o N _ setT U f x (D x)
    (subsetT _) (U_interior x Ux) (actual x)).
have b0 := ltW (lt_trans c0 cb).
have interval : -(b^+2) < -(c^+2) by rewrite ltrN2 (ltr_sqr (ltW c0) b0).
pose good t := forall K : set X, compact K -> K `<=` U -> (eta (localcut t) K < +oo)%E.
pose bad := `]-(b^+2),-(c^+2)[ `\` [set t : S | good t].
have [valid _] := (@allard_4_10_2 R n 1) U V _ _ f U D grad open_U is_V eta_finite interval
  (fun x _ => f_cont x) open_U (@subset_refl _ U) (fun x h => h.1.1)
  smooth_U actual_U (fun x _ => field x).
have null : Leb bad=0%E := valid.
have null_radii := @allard_almgren_3_radial_level_preimage_null R c bad c0 null.
apply: (@measure_null_subset R S Leb LM _ _ _ null_radii).
move=> r [in_range fails].
have /andP[cr rb] : c < r < b by move: in_range; rewrite set_itvoo.
have r0 := lt_trans c0 cr.
have rd := lt_trans rb bd.
split; first exact cr.
split.
- rewrite set_itvoo; change (-(b^+2) < -(r^+2) < -(c^+2)).
  by rewrite !ltrN2 (ltr_sqr (ltW r0) b0) (ltr_sqr (ltW c0) (ltW r0)) rb cr.
move=> regular; apply: fails.
have compact_d := @euclidean_inner_closed_ball_compact R n a d.
have is_core := allard_local_base_cut_varifold is_V compact_d d_U.
have d_interior : B d `<=` interior (C d).
  move=> x near; apply: (filterS (P:=B d)); first by move=> y close_y; exact: ltW close_y.
  exact: (open_nbhs_nbhs (conj (metric_open_ball_open a d) near)).
have r_interior : B r `<=` interior (C d) by move=> x near; exact: d_interior x (lt_trans near rd).
have r_U : B r `<=` U by move=> x near; exact: d_U x (ltW (lt_trans near rd)).
have stationary_core : total_first_variation (core V (C d)) (B r)=0%E.
  rewrite -(@allard_local_total_first_variationE R n 1 U V is_V (C d) (B r) compact_d d_U r_interior).
  exact: (@measure_null_subset R X (eta V) eta_measure (B r) U r_U stationary).
have small_core : measure_restrict (core V (C d)) (pi @^-1` B r) = cut r.
  apply: funext=> A; rewrite /measure_restrict; apply: allard_local_base_cut_agreement.
  by move=> z [near _]; exact: ltW (lt_trans near rd).
have [is_cut [_ boundary]] := @allard_almgren_3_spherical_cut_support R n (core V (C d)) a r is_core stationary_core.
rewrite small_core in is_cut boundary.
have is_localcut : @allard_local_varifold R n 1 U (localcut (-(r^+2))).
  exact: (@allard_superlevel_local_varifold R n 1 U V f (-(r^+2)) is_V f_cont).
have local_core : core (localcut (-(r^+2))) (C d) = cut r.
  apply: funext=> A.
  rewrite /allard_local_base_cut /allard_local_compact_cut /allard_superlevel_varifold
    /allard_local_to_ambient /measure_pushforward /measure_restrict.
  congr V.
  have level_on_ball z : -(r^+2) < f z <-> B r z.
    rewrite /allard_almgren_radial_level ltrN2 /metric_open_ball /mkset metric_sym inner_metric_distanceE.
    by rewrite (ltr_sqr (inner_norm_nonnegative IP _) (ltW r0)).
  apply/seteqP; split=> z.
  - by move=> [level [_ in_A]]; split; first exact: (level_on_ball (set_val z).1).1 level.
  move=> [in_B in_A]; split; first exact: (level_on_ball (set_val z).1).2 in_B.
  by split; first exact: ltW (lt_trans in_B rd).
have regular_on_ball : (eta (localcut (-(r^+2))) (B d) < +oo)%E.
  apply: le_lt_trans (measure_mono (allard_local_total_first_variation_is_measure is_localcut) _) (regular (C d) compact_d d_U).
  by move=> x near; exact: ltW near.
have finite_on_ball : (total_first_variation (cut r) (B d) < +oo)%E.
  by rewrite -local_core -(@allard_local_total_first_variationE R n 1 U _ is_localcut (C d) (B d) compact_d d_U d_interior).
have measure_cut := total_first_variation_is_measure is_cut.
have off_support := @allard_support_complement_null R n (total_first_variation (cut r)) measure_cut.
have cover : setT `<=` B d `|` (~` measure_support (total_first_variation (cut r))).
  move=> x _; case: (pselect (measure_support (total_first_variation (cut r)) x))=> supported; last by right.
  left; change (mdist a x < d); by rewrite (boundary x supported).2.
have bound := measure_binary_cover measure_cut cover.
rewrite off_support adde0 in bound.
split; first exact is_cut.
split.
  have finite_C : (varifold_weight (core V (C d)) (C d)< +oo)%E.
    exact: (radon_compact_finite (allard_3_1 is_core).2 compact_d).
  rewrite -small_core /varifold_weight /measure_pushforward preimage_setT /measure_restrict setIT.
  have subset_ball : pi @^-1` B r `<=` pi @^-1` C d.
    by move=> z near; exact: ltW (lt_trans near rd).
  have compare := @measure_mono R GB (core V (C d)) (varifold_measure is_core) _ _ subset_ball.
  exact: le_lt_trans compare finite_C.
split; first exact: le_lt_trans bound finite_on_ball.
have equal A : A `<=` pi @^-1` B r -> cut r A=core V (C d) A.
  move=> A_B; rewrite -small_core /measure_restrict; congr (core V (C d) _).
  by apply/seteqP; split=> z; [case|move=> hz; split; first exact: A_B].
by rewrite (@allard_first_variation_locality R n 1 (cut r) (core V (C d)) (B r)
  is_cut is_core (metric_open_ball_open a r) equal (B r) (subset_refl _)).
Qed.

End SphericalCutLocalCore.
