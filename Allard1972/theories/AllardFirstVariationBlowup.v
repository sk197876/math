(** Allard (1972), proof of 4.12(2), p. 442.
    Apply the dilation law after translating the centre to zero.
    The variation on an open ball of the image is bounded by the
    scaled variation on the corresponding closed ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets cardinality reals constructive_ereal ereal topology normedtype sequences ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm HilbertFormCompactness TensorUP Hom
  HomeomorphismUP EquivariantPushforward NormDifferentialUP NormClassOneUP
  NormRegularity NormRegularityOperations NormOpenDomainLaws
  MetricClosedBalls CoveringFamilyUP MetricDensities PositiveRadiusFiniteApproximation
  EuclideanBallVolume MeasureIndexedCover NonnegativeSum.
From Allard Require Import AllardGrassmann AllardVarifolds AllardImageVarifold
  AllardVarifoldScalings AllardVarifoldBlowup AllardFirstVariation
  AllardFirstVariationFunctional AllardFirstVariationAffineAction
  AllardFirstVariationDilation AllardFirstVariationLowerLimit AllardWeakTopology
  AllardExtendedLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FirstVariationBlowup.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation H r := (@varifold_homothety R n r).
Local Notation T a := (@varifold_translation R n a).
Local Notation DT a := (@varifold_translation_differential R n a).
Local Notation translated a V := (image_varifold (T a) (DT a) V).
Local Notation ob := (@metric_open_ball R X).
Local Notation cb := (@metric_closed_ball R X).
Local Notation variation := (@total_first_variation R n k).

(** Source for [first_variation_translation_open_bound]: the
    translated pullback in the proof of Allard 4.12, p. 442. *)
Local Lemma first_variation_translation_open_bound
    (V : set GB -> \bar R) (a : E) (G : set X) :
  is_varifold V -> open G ->
  (variation (translated a V) G <= variation V (T a @^-1` G))%E.
Proof.
move=> is_V open_G.
have class_one := @varifold_translation_class_one R n a.
have homeomorphism := @varifold_translation_homeomorphism R n a.
have continuous_T := homeomorphism_continuous homeomorphism.
have proper_T := homeomorphism_with_inverse_proper homeomorphism.
have open_preimage : @open [the topologicalType of X] (T a @^-1` G).
  by move/continuousP: continuous_T; apply.
have smooth : norm_class_all_orders hN hN setT (T a).
  move=> j; apply: norm_class_add.
  - apply: (@norm_class_linear R E E N N hN hN setT (DT a 0) j).
    + by move=> x _; exact: norm_full_domain_interior.
    + exact: (norm_differential_bounded (norm_class_one_differential class_one (a:=0) I)).
  - apply: norm_class_constant=> x _.
    exact: norm_full_domain_interior.
have differential x : has_norm_differential N N setT (T a) x (DT a x).
  exact: (norm_class_one_differential class_one I).
rewrite (total_first_variation_open _ open_G).
apply: ge_ereal_sup=> _ [g [Dg [admissible ->]]].
have pullback := first_variation_pullback_admissible smooth differential
  continuous_T proper_T admissible.
pose gT x := g (T a x).
pose DgT x := Dg (T a x).
have chain : (fun x => hom_comp (Dg (T a x)) (DT a x)) = DgT.
  apply: boolp.funext=> x; by apply: hom_ext=> v.
have admissible_T : first_variation_admissible (T a @^-1` G) gT DgT.
  by rewrite chain in pullback.
have [test_g _ _] := admissible.
have [test_gT _ _] := admissible_T.
have pos : 0 < (1 : R) by exact: ltr01.
have action := @first_variation_affine_action R n k V (T a) (DT a) 1 1
  g gT Dg DgT is_V (varifold_translation_immersion a) pos pos
  (translation_image_bundle_map a) (translation_image_jacobian a) test_g test_gT.
have value : first_variation (translated a V) Dg = first_variation V DgT.
  rewrite action ?divr1 ?mul1r //.
  by move=> y; rewrite scale1r.
rewrite value (total_first_variation_open _ open_preimage).
apply: ereal_sup_ubound.
by exists gT, DgT.
Qed.

(** Source for [varifold_blowup_first_variation_bound]: the
    comparison on balls from Allard 4.12, p. 442, used in the
    proof of Allard 6.4, pp. 458–459. *)
Theorem varifold_blowup_first_variation_bound
    (V : set GB -> \bar R) (a : E) (r s : R) :
  is_varifold V -> 0 < r ->
  (variation (varifold_blowup V a r) (ob (0%R : E) s) <=
    (r^+k/r)%:E * variation V (cb a (s/r)))%E.
Proof.
move=> is_V rp.
pose U : set X := H r @^-1` (ob (0%R : E) s).
have is_T := allard_3_2_1_varifold is_V (varifold_translation_immersion (-a)).
have dilation_continuous := homeomorphism_continuous (@varifold_homothety_homeomorphism R n r rp).
have open_U : open U.
  move/continuousP: dilation_continuous; apply.
  exact: metric_open_ball_open.
rewrite /varifold_blowup (allard_4_12_1 _ is_T rp) -/U.
apply: lee_wpmul2l.
  rewrite lee_fin; exact: divr_ge0 (exprn_ge0 _ (ltW rp)) (ltW rp).
refine (le_trans (@first_variation_translation_open_bound V (-a) U is_V open_U) _).
apply: total_first_variation_mono.
rewrite -(varifold_blowup_ball a s rp).
move=> x hx.
change (is_true (@mdist R X (0%R : E) (r *: (x-a)) < s)) in hx.
exact: ltW hx.
Qed.

End FirstVariationBlowup.

Section StationaryTangent.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation ob := (@metric_open_ball R X).
Local Notation cb := (@metric_closed_ball R X).
Local Notation variation := (@total_first_variation R n k.+1).
Local Notation alpha := (euclidean_unit_ball_volume R k).

(** Source for [allard_4_12_2]: Allard 4.12(2), p. 442.
    The nonnegative upper density is zero when the stated
    common density is zero. Apply 4.11 on open balls
    after estimating the variation of the blowups. *)
Theorem allard_4_12_2 (V C : set GB -> \bar R) (a : E) :
  is_varifold V -> upper_metric_density k (variation V) (a : X) = 0%E ->
  varifold_tangents V a C -> is_stationary_first_variation C.
Proof.
move=> is_V zero_density tangent.
have [is_C [r [rp r_inf weak_limit]]] :=
  (@varifold_tangents_blowup R n k.+1 V a C is_V).1 tangent.
have tests := (@allard_2_6_2_b R GB (fun i => varifold_blowup V a (r i)) C).1 weak_limit.
have vanishes s : 0 < s -> variation C (ob (0%R : E) s) = 0%E.
  move=> sp.
  apply/eqP; rewrite eq_le; apply/andP; split.
    2: exact (@total_first_variation_ge0 R n k.+1 C _ is_C).
  apply: le_trans (@allard_4_11 R n k.+1 (fun i => varifold_blowup V a (r i)) C
    (ob (0%R : E) s) tests (metric_open_ball_open (0%R : X) s)) _.
  apply: ereal_le_real_approx=> b below.
  have [bp|bn] := ltP 0 b; last by rewrite lee_fin.
  pose D := alpha * s^+k.
  have Dp : 0 < D := metric_ball_density_denominator_positive k sp.
  pose epsilon := b / (2*D).
  have epsilon_positive : 0 < epsilon.
    by apply: divr_gt0 bp _; exact: mulr_gt0 (ltr0n R 2) Dp.
  have upper_zero :
      (upper_metric_density k (variation V) (a : X) <= (0 : R)%:E)%E.
    by rewrite zero_density.
  have [d [dp density_bound]] :=
    positive_radius_upper_finite_approximation upper_zero epsilon_positive.
  have lower := limn_einf_gt below.
  have small : \forall i \near \oo, 0 < s / r i < d.
    have /cvgryPgt /(_ (s/d)) := r_inf.
    apply: filterS=> i hi; rewrite divr_gt0 ?rp //=.
    by rewrite ltr_pdivrMr ?rp // mulrC -ltr_pdivrMr.
  have [i [above near]] := filter_ex (filterI lower small).
  have bounded := density_bound _ near.
  have radius_positive := (andP near).1.
  have denom_positive := metric_ball_density_denominator_positive k radius_positive.
  rewrite add0r /metric_ball_density inver (gt_eqF denom_positive)
    (lee_pdivrMr _ _ denom_positive) -EFinM in bounded.
  have scale_positive : 0 < r i ^+ k.+1 / r i by rewrite divr_gt0 ?exprn_gt0 ?rp.
  have estimate := @varifold_blowup_first_variation_bound R n k.+1 V a (r i) s
    is_V (rp i).
  have scale_nonnegative : (0 <= (r i ^+ k.+1 / r i)%:E)%E.
    by rewrite lee_fin ltW.
  have bound := le_trans estimate (lee_wpmul2l scale_nonnegative bounded).
  have rn : r i != 0 by rewrite (gt_eqF (rp i)).
  have scaling : r i ^+ k.+1 / r i * (epsilon * (alpha*(s/r i)^+k)) = b/2.
    have power : r i ^+ k * (s/r i)^+k = s^+k.
      by rewrite -exprMn [r i*(s/r i)]mulrC divfK.
    have scale : r i ^+ k.+1 / r i = r i ^+ k.
      by rewrite exprSr -mulrA mulfV // mulr1.
    have regroup : r i ^+ k * (epsilon * (alpha*(s/r i)^+k)) =
        epsilon * (alpha * (r i ^+ k * (s/r i)^+k)) by ring.
    rewrite scale regroup power -/D /epsilon.
    field; by rewrite (gt_eqF Dp).
  move: bound; rewrite -EFinM scaling=> bound.
  have too_large := lt_le_trans above bound.
  have contradictory : b < b/2 by move: too_large; rewrite lte_fin.
  by exfalso; move: contradictory; rewrite ltr_pdivlMr ?ltr0n //; lra.
apply/(stationary_total_first_variation is_C).
rewrite /is_stationary_in.
apply/eqP; rewrite eq_le; apply/andP; split.
  2: exact (@total_first_variation_ge0 R n k.+1 C _ is_C).
have cover : setT `<=` \bigcup_(j in [set: nat]) ob (0%R : E) j.+1%:R.
  move=> x _.
  pose distance := @mdist R X (0%R : E) x.
  pose j := Num.Def.archi_bound distance.
  exists j=> //.
  change (distance < j.+1%:R).
  have distance_nonnegative : 0 <= distance := mdist_ge0 _ _.
  have bound_j : distance < j%:R := archi_boundP distance_nonnegative.
  have enlarge : (j%:R <= j.+1%:R :> R) by rewrite ler_nat leqnSn.
  exact (lt_le_trans bound_j enlarge).
have bound := @measure_indexed_cover R X nat
  (variation C) (@total_first_variation_is_measure R n k.+1 C is_C)
  setT setT (fun j => ob (0%R : E) j.+1%:R) (countableP [set: nat]) cover.
apply: le_trans bound _.
rewrite nonnegative_sum_zero // => j _.
exact (vanishes j.+1%:R (ltr0n R j.+1)).
Qed.

End StationaryTangent.
