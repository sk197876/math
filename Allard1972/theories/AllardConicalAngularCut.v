(** Allard (1972), proof of 5.2(2)(b), p. 447.
    A smooth angular superlevel restriction annihilates each
    radial test field supported away from the origin. A smooth
    cutoff extends the angular function across the origin, and
    locality removes the cutoff from the tested variation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm HilbertFormCompactness FiniteCoordinates Hom
  RealNormUP NormMetric NormRegularity NormRegularityOperations
  NormDifferentialUP NormDifferentialLocal NormClassOneUP NormClassZeroTopology
  ScalarNormExtendedEmbedding EuclideanDistributionMeasureContext
  DifferentialGradientUP DifferentialGradientConstruction
  MetricSubsetBackground RealMetricBackground CountableOrderIntervals
  MeasureUP MeasureRestriction MeasurePushforward MeasureSupport
  MeasureAlmostUP MeasureAlmostBasic TopologicalBorel ContinuousBorelPreimages.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariation
  AllardFirstVariationFunctional AllardLocalVarifolds
  AllardLocalFirstVariation AllardLocalFiniteAmbient
  AllardSliceVariationStatement AllardSuperlevelVariation
  AllardSuperlevelVariationOpen AllardRadialSmoothLocalisation
  AllardConicalAngularDerivative AllardConicalSuperlevelVariation
  AllardZeroSetTangencyOpen.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Import numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConicalAngularCut.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation F := (real_norm_metric_space hN).
Local Notation S := (real_line_metric R).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable U : set X.
Local Notation A := (U `\` [set (0 : X)]).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V : set L -> \bar R.
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation nu := (@allard_local_total_first_variation R n k U V).
Variable f : X -> R^o.
Local Notation cone := (A `&` [set x : X | 0 < f x]).
Local Notation W := (measure_restrict ambient (pi @^-1` cone)).

Lemma allard_5_2_2_angular_open :
  open U -> norm_class_all_orders hN hAbs A f -> open cone.
Proof.
move=> open_U smooth_f.
have open_A : open A.
  apply: openI open_U _; apply: closed_openC; apply: accessible_closed_set1.
  exact: hausdorff_accessible (@metric_hausdorff R X).
have contin_f x : A x -> @continuous_at X S x f.
  move=> Ax.
  have cont := @norm_class_zero_continuous_at R E R^o N abs hN hAbs A f x
    (norm_class_continuous (smooth_f 0%N)) Ax.
  exact: (continuous_comp (@euclidean_distribution_inner_to_norm R n x)
    (continuous_comp cont (@scalar_norm_real_identity_continuous R (f x)))).
rewrite openE=> x [Ax fx].
have near_A := open_nbhs_nbhs (conj open_A Ax).
have near_pos : nbhs (f x : S) [set t : S | 0 < t].
  apply: (metricType_numDomainType.nbhs_mdistP (f x : S) _).2.
  exists (f x); first exact: fx.
  move=> t; change (`|f x-t| < f x -> 0 < t)=> ht.
  have lt := le_lt_trans (ler_norm (f x-t)) ht.
  by move: lt; rewrite ltrBlDr ltrDl.
exact: filterI near_A (contin_f x Ax _ near_pos).
Qed.

Lemma allard_5_2_2_angular_cut_varifold :
  open U -> allard_local_varifold V -> (V setT < +oo)%E ->
  norm_class_all_orders hN hAbs A f -> is_varifold W.
Proof.
move=> open_U is_V finite_V smooth_f.
have open_cone := allard_5_2_2_angular_open open_U smooth_f.
have is_ambient := allard_finite_local_to_ambient_varifold open_U is_V finite_V.
have borel_cone : borel_set (pi @^-1` cone).
  exact: (@continuous_borel_preimage GB X pi (@grassmann_bundle_point_continuous R n k)
    cone (open_borel_set open_cone)).
exact: slice_restrict_varifold is_ambient borel_cone.
Qed.

Theorem allard_5_2_2_radial_angular_cut
    (theta : R -> R) (Dg : E -> Hom E E) (C : set X) :
  let g (x : E) := theta (N x) *: x in
  let spt := closure [set x : X | g x <> (0 : E)] in
  open U -> allard_local_varifold V -> (V setT < +oo)%E -> nu U = 0%E ->
  norm_class_all_orders hN hAbs A f ->
  (forall x t, A x -> 0 < t -> A (t *: x) -> f (t *: x) = f x) ->
  measure_almost_everywhere_on ambient (pi @^-1` U)
    [set z : GB | (set_val z.2 : Hom E E) z.1 = z.1] ->
  is_first_variation_test_field setT g Dg ->
  compact C -> C `<=` U -> spt `<=` interior C -> spt `<=` A ->
  is_varifold W /\ first_variation W Dg = 0.
Proof.
move=> g spt open_U is_V finite_V stationary smooth_f homogeneous radial
  test_g compact_C C_U spt_C spt_A.
have open_A : open A.
  apply: openI open_U _; apply: closed_openC; apply: accessible_closed_set1.
  exact: hausdorff_accessible (@metric_hausdorff R X).
have contin_f x : A x -> @continuous_at X S x f.
  move=> Ax.
  have cont := @norm_class_zero_continuous_at R E R^o N abs hN hAbs A f x
    (norm_class_continuous (smooth_f 0%N)) Ax.
  exact: (continuous_comp (@euclidean_distribution_inner_to_norm R n x)
    (continuous_comp cont (@scalar_norm_real_identity_continuous R (f x)))).
have is_W := allard_5_2_2_angular_cut_varifold open_U is_V finite_V smooth_f.
have compact_spt : @compact X spt := test_field_support_compact test_g.
have [chi [Dchi [H [K [M [[open_H [spt_H on_H]]
    [compact_K [K_A off_K]] [cont_chi range_chi] [smooth_chi diff_chi] _]]]]]] :=
  allard_radial_smooth_localisation open_A compact_spt spt_A.
pose O := H `&` A.
have open_O : open O := openI open_H open_A.
have spt_O : spt `<=` O by move=> x hx; split; [exact: spt_H | exact: spt_A].
have O_U : O `<=` U by move=> x [_ [Ux _]].
pose cut_f (x : X) := chi x * f x.
have same_f x : O x -> f x = cut_f x.
  by move=> [Hx _]; rewrite /cut_f (on_H x Hx) mul1r.
have contin_cut x : U x -> @continuous_at X S x cut_f.
  move=> Ux; case: (pselect (A x))=> [Ax|off_A].
    exact: (@continuousM R X chi f x (@cont_chi x) (contin_f x Ax)).
  have outside : ~ K x by move=> Kx; exact: off_A (K_A x Kx).
  have closed_K := compact_closed (@metric_hausdorff R X) compact_K.
  have near_outside := open_nbhs_nbhs (conj (closed_openC closed_K) outside).
  have near_zero : \forall y \near x, cut_f y = 0.
    by apply: (filterS _ near_outside)=> y Ky; rewrite /cut_f (off_K y Ky).1 mul0r.
  rewrite /continuous_at [cut_f x](_ : cut_f x = 0); last first.
    by rewrite /cut_f (off_K x outside).1 mul0r.
  move=> P near_P.
  apply: (filterS _ near_zero)=> y eq_zero.
  by change (P (cut_f y : S)); rewrite eq_zero; exact: nbhs_singleton near_P.
have smooth_cut : norm_class_all_orders hN hAbs O cut_f.
  move=> j; apply: (norm_class_domain_agreement same_f).
  exact: (@norm_class_open_restriction R E R^o N abs hN hAbs A O f j
    (fun _ hx => hx.2) (fun x hx => open_norm_domain_interior open_O hx) (smooth_f j)).
have [Df class_D] := (@norm_class_firstP R E R^o N abs hN hAbs A f).1 (smooth_f 1%N).
have diff_f x : A x -> has_norm_differential N abs A f x (Df x).
  exact: (@norm_class_one_differential R E R^o N abs A f Df class_D x).
have diff_cut x : O x -> has_norm_differential N abs O cut_f x (Df x).
  move=> Ox; apply: (norm_differential_domain_agreement hN same_f).
  exact: (@norm_differential_restrict R E R^o N abs A O f x (Df x)
    (fun _ hx => hx.2) (open_norm_domain_interior open_O Ox) (diff_f x Ox.2)).
have [gradf gradient] := choice (fun x =>
  @finite_differential_gradient_exists R E _ IP n
    (@coordinate_basis R n) (@coordinate_basisP R n) (Df x)).
have radial_diff x : spt x -> Df x x = 0.
  move=> hx; have Ax := spt_A x hx.
  apply: (allard_5_2_2_angular_differential (diff_f x Ax))=> t t0 At.
  exact: homogeneous x t Ax t0 At.
have [is_cut variation_zero] :=
  @allard_5_2_2_radial_superlevel_variation R n k U V cut_f
    theta Dg C O Df gradf open_U is_V stationary contin_cut test_g
    compact_C C_U spt_C open_O spt_O O_U smooth_cut diff_cut
    (fun x _ => gradient x) radial_diff radial.
pose Z := allard_superlevel_varifold V cut_f 0.
have is_cut_Z := allard_local_base_cut_varifold is_cut compact_C C_U.
pose G := O `&` interior C.
have open_G : open G := openI open_O (open_interior _).
have spt_G : spt `<=` G by move=> x hx; split; [exact: spt_O | exact: spt_C].
have agreement B : B `<=` pi @^-1` G -> W B = allard_local_base_cut Z C B.
  move=> B_G; rewrite allard_local_base_cut_agreement; last first.
    by move=> z Bz; exact: (@interior_subset X C _ (B_G z Bz).2).
  rewrite /Z /allard_superlevel_varifold /allard_local_to_ambient
    /measure_pushforward /measure_restrict.
  congr V; apply/seteqP; split=> z.
  - move=> [[_ fz] Bz]; split; last exact: Bz.
    change (is_true (0 < cut_f (pi (set_val z)))).
    by rewrite -(same_f _ (B_G _ Bz).1).
  - move=> [fz Bz]; split; last exact: Bz.
    split; first exact: (B_G _ Bz).1.2.
    change (is_true (0 < f (pi (set_val z)))).
    by rewrite (same_f _ (B_G _ Bz).1).
split; first exact: is_W.
by rewrite (slice_first_variation_locality is_W is_cut_Z open_G agreement test_g spt_G).
Qed.

End ConicalAngularCut.
