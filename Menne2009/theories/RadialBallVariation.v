(** Menne (2009), proof of 2.5 by the variant of Allard 8.3, p. 256.
    The variation of the varifold restricted to the open ball
    is at most the original variation on that ball plus the
    derivative of the open-ball mass. Localise each variation
    test to a compact neighbourhood of the closed ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom RealNormUP RealMetricBackground NormDifferentialUP NormRegularity InnerNormDifferential InnerProductLaws
  NormRegularityOperations NormDifferentialLocal NormDifferentialScalarProduct DifferentialGradientUP
  CoveringFamilyUP MetricClosedBalls MetricPairDistance NormMetricScaleContinuity MetricSubsetBackground HilbertFormCompactness
  MeasureUP MeasureBasic MeasureRestriction MeasureSupport MeasurePushforward RealCurveDerivativeUP
  ExtendedRealBounds.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariation AllardFirstVariationFunctional
  AllardLocalVarifolds AllardLocalFirstVariation AllardSliceVariationStatement AllardSliceVariation
  AllardRadialSmoothLocalisation AllardFirstVariationSupportAgreement AllardZeroSetTangencyOpen.
From Menne2009 Require Import RadialCutVariation RadialSuperlevelGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialBallVariation.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation GB := (grassmann_bundle R n k).
Local Notation point := (@grassmann_bundle_point R n k).
Variable U : set X.
Local Notation L := (@metric_subset R GB (point @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation variation := (@allard_local_total_first_variation R n k U V).
Local Notation mu := (varifold_weight ambient).
Variables (a : X) (r v : R) (C : set X).
Local Notation B := (metric_open_ball a).
Local Notation closed_B := (metric_closed_ball a r).
Local Notation f := (fun x : X => (-N (x-a) : R^o)).
Local Notation slice := (allard_superlevel_varifold V f (-r)).
Local Notation W := (@allard_local_base_cut R n k U slice C).

Theorem menne2009_2_5_radial_ball_variation :
  0 < r -> open U -> allard_local_varifold V ->
  (forall K : set X, compact K -> K `<=` U -> (variation K < +oo)%E) ->
  compact C -> C `<=` U -> compact closed_B -> closed_B `<=` interior C ->
  (forall s, s <= r -> mu (B s) \is a fin_num) ->
  has_real_curve_derivative (fun s => fine (mu (B s))) r v ->
  (total_first_variation W setT <= variation (B r)+v%:E)%E.
Proof.
move=> r0 open_U is_V finite_V compact_C C_U compact_ball interior_ball finite_mass differentiation.
have radialE x : f x = -mdist a x by rewrite inner_metric_distanceE -inner_normN opprB.
have continuous_f : continuous (f : X -> real_line_metric R).
  apply: (@metric_fixed_lipschitz_continuous R X (real_line_metric R) f 1 ler01)=> x y.
  rewrite real_line_metric_distanceE !radialE -opprB normrN mul1r.
  have compare := @metric_pair_distance_change_bound R X a x a y.
  by rewrite mdistxx add0r in compare; rewrite opprK addrC.
have slice_local := @slice_superlevel_local R n k U V f is_V (fun x _ => continuous_f x) (-r).
have is_W := allard_local_base_cut_varifold slice_local compact_C C_U.
have outside_closed : varifold_weight W (~` closed_B) = 0%E.
  rewrite /varifold_weight /allard_local_base_cut /allard_local_compact_cut
    /allard_superlevel_varifold /measure_pushforward /measure_restrict.
  have empty : [set z : L | -r < f (inc z).1] `&`
      (inc @^-1` (point @^-1` C) `&` (inc @^-1` (point @^-1` (~` closed_B)))) = set0.
    apply/seteqP; split=> z // [inside [_ outside]].
    change (is_true (-r < f (inc z).1)) in inside.
    move: inside; rewrite radialE ltrN2=> inside.
    exact: outside (ltW inside).
  by rewrite empty (measure_empty is_V.1).
have support_ball : measure_support (varifold_weight W) `<=` closed_B.
  move=> x; rewrite measure_support_formula=> h; apply: contrapT=> out; apply: h.
  exists (~`closed_B); last exact: out.
  split; last exact: outside_closed.
  exact: closed_openC (@metric_closed_ball_closed R X a r).
have [chi [Dchi [H [K [M [[open_H [in_H chi_one]] [compact_K [in_C cut_zero]]
    [_ chi_range] [chi_smooth chi_diff] _]]]]]] :=
  @allard_radial_smooth_localisation R n (interior C) closed_B (@open_interior _ C) compact_ball interior_ball.
pose O := U `\` [set a].
have open_O : open O.
  have centre_closed := @accessible_closed_set1 X (hausdorff_accessible (@metric_hausdorff R X)) a.
  exact: openI open_U (closed_openC centre_closed).
have O_U : O `<=` U by move=> x [].
have O_radial : O `<=` [set x : E | x != a].
  by move=> x [_ different]; apply/eqP.
have smooth : norm_class_all_orders hN hAbs O f.
  move=> j; apply: (@norm_class_open_restriction R E R^o N (fun t => `|t|) hN hAbs _ O f j O_radial).
  - exact: (fun x => @open_norm_domain_interior R n O x open_O).
  - exact: (@menne2009_2_5_radial_smooth_at_centre R n a j).
rewrite total_first_variation_open; last exact: openT.
rewrite /first_variation_open_mass.
apply: ge_ereal_sup=> value [g [Dg [[test_g _ g_bound] ->]]].
pose g' x := chi x *: g x.
pose Dg' x := scalar_vector_product_linear_term (chi x) (g x) (Dchi x) (Dg x).
have test_g' := @test_field_product R n chi Dchi g Dg chi_smooth chi_diff test_g.
have g'_bound x : N (g' x) <= 1.
  rewrite /g' inner_normZ ger0_norm; last exact: (andP (chi_range x)).1.
  have compare := ler_wpM2r (inner_norm_nonnegative IP (g x)) (andP (chi_range x)).2.
  by apply: le_trans compare _; rewrite mul1r; exact: g_bound.
have support_g' : closure [set x : X | g' x <> (0 : E)] `<=` interior C.
  apply: subset_trans _ in_C.
  have K_closed : closed K := compact_closed (@metric_hausdorff R X) compact_K.
  have closure_K := (closure_id K).1 K_closed.
  rewrite closure_K.
  apply: closureS=> x nonzero; apply: contrapT=> x_out; apply: nonzero.
  by rewrite /g' (cut_zero x x_out).1 scale0r.
have agreement : first_variation W Dg = first_variation W Dg'.
  apply: (@first_variation_open_support_agreement R n k W g g' Dg Dg' H is_W test_g test_g' open_H
    (subset_trans support_ball in_H))=> x Hx.
  by rewrite /g' (chi_one x Hx) scale1r.
rewrite agreement.
apply: (@menne2009_2_5_radial_cut_test_bound R n k U V a r v g' Dg' C O r0 open_U is_V finite_V
  continuous_f test_g' g'_bound compact_C C_U support_g' open_O O_U _ _ _ _ finite_mass differentiation).
- move=> x [[[xU _] level] _]; split=> //= equal.
  have xa : x = a := equal.
  change (f x = -r) in level.
  by move: level; rewrite xa radialE mdistxx oppr0=> /eqP; rewrite eq_sym oppr_eq0 (gt_eqF r0).
- exact: smooth.
- move=> x xO.
  have differential := (@menne2009_2_5_radial_derivative R n a x
    (ltac:(by rewrite eq_sym; exact: O_radial x xO))).1.
  exact: (norm_differential_restrict (fun _ _ => I) (open_norm_domain_interior open_O xO) differential).
- move=> x xO.
  exact: (@menne2009_2_5_radial_derivative R n a x (ltac:(by rewrite eq_sym; exact: O_radial x xO))).2.1.
Qed.

End RadialBallVariation.
