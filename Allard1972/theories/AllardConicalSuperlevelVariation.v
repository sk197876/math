(** Allard (1972), proof of 5.2(2)(b), p. 447.
    For a radial vector field supported in an annulus,
    the boundary term from cutting by a homogeneous
    angular function is zero. This applies 4.10(1) to
    the cut C⌞{f>0}. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals ereal topology normedtype sequences subtype_topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormedTopology HilbertFormCompactness InnerProductUP Bilinear Hom TensorUP MetricSubsetBackground
  RealNormUP RealMetricBackground NormDifferentialUP NormRegularity DifferentialGradientUP
  MeasureUP MeasureBasic MeasurePushforward MeasureAlmostUP MeasureAlmostBasic
  MeasureSupport MeasureSubsetIntegral MeasureConullZeroIntegral MeasureIntegralUniqueness
  MeasureRestriction MeasureFamilySupremum MeasureFamilySupremumUP ExtendedRealBoundsUP
  PartialZeroExtension CompactSupportFunctionUP SummableRealFunctionUP
  ExtendedRealOrderTopology.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariation
  AllardFirstVariationFunctional AllardLocalVarifolds AllardLocalFirstVariation
  AllardSuperlevelVariationOpen AllardLocalRepresentationCorollaries AllardSliceVariation
  AllardSliceVariationStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConicalSuperlevelVariation.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation inner := (@euclidean_inner_product R n).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation mu := (varifold_weight ambient).
Local Notation nu := (@allard_local_total_first_variation R n k U V).
Local Notation spt g := (closure [set x : X | g x <> (0 : E)]).

Theorem allard_5_2_2_radial_superlevel_variation (f : X -> R^o)
    (theta : R -> R) (Dg : E -> Hom E E) (C O : set X)
    (Df : E -> Hom E R^o) (gradf : E -> E) :
  let g (x : E) := theta (N x)*:x in
  open U -> allard_local_varifold V -> nu U = 0%E ->
  (forall x, U x -> {for x, continuous (f : X -> real_line_metric R)}) ->
  is_first_variation_test_field setT g Dg ->
  compact C -> C `<=` U -> spt g `<=` interior C -> open O ->
  spt g `<=` O -> O `<=` U ->
  norm_class_all_orders hN hAbs O f ->
  (forall x, O x -> has_norm_differential N abs O f x (Df x)) ->
  (forall x, O x -> is_differential_gradient inner (Df x) (gradf x)) ->
  (forall x, spt g x -> Df x x = 0) ->
  measure_almost_everywhere_on ambient (pi @^-1` U)
    [set z : GB | (set_val z.2 : Hom E E) z.1 = z.1] ->
  allard_local_varifold (allard_superlevel_varifold V f 0) /\
  first_variation (@allard_local_base_cut R n k U (allard_superlevel_varifold V f 0) C) Dg = 0.
Proof.
move=> g open_U is_V stationary cont_f test_g compact_C C_U g_C open_O g_O O_U
  smooth_f differential gradient homogeneous radial.
have measure_nu := allard_local_total_first_variation_is_measure is_V.
have measure_amb := measure_pushforward_is_measure inc is_V.1.
have null_nu A : nu A = 0%E.
  apply/le_anti/andP; split; last exact: measure_nonnegative.
  apply: (extended_real_supremum_least (measure_family_supremum_specification _ _ _)).
  move=> _ [K [[compact_K K_U] ->]].
  have in_K : interior K `&` A `<=` interior K := @subIsetl X (interior K) A.
  rewrite /measure_restrict -(allard_local_total_first_variationE is_V compact_K K_U in_K).
  have in_U := subset_trans in_K (subset_trans (@interior_subset X K) K_U).
  have compare := @measure_mono R X nu measure_nu (interior K `&` A) U in_U.
  by rewrite stationary in compare.
have finite D : compact D -> D `<=` U -> (nu D < +oo)%E by move=> _ _; rewrite null_nu ltey.
have relevant : U `&` measure_support mu `&` [set x | f x = 0] `&` spt g `<=` O.
  by move=> x [_ gx]; exact: g_O x gx.
have [is_cut [a [ell [d [I [int stationary_d shell limit balance]]]]]] :=
  @allard_4_10_1_open_eta R n k U V f 0 g Dg C O Df gradf open_U is_V
    finite cont_f test_g compact_C C_U g_C open_O O_U relevant smooth_f differential gradient.
have a0 : a = 0.
  apply: EFin_inj; apply: (measure_integral_unique int).
  by apply: (measure_almost_zero_integral measure_nu); exact: null_nu.
have shell_zero h : 0 < h < d -> I h = 0.
  move=> hr; have existing := shell h hr.
  rewrite /is_measure_subset_integral in existing.
  apply: EFin_inj; apply: (measure_integral_unique existing).
  apply: (measure_almost_zero_integral measure_amb).
  apply: (measure_almost_everywhere_mono measure_amb _ ((measure_almost_everywhere_on_implication _ _ _).1 radial)).
  move=> z tangent_z.
  change (PartialFunctionUP.partial_function_graph (partial_function_zero_extension (0 : extended_real_line R)
    [set z : GB | 0 < f z.1 < 0+h]
    (real_total_integrand (fun z : GB => inner ((set_val z.2 : Hom E E) (g z.1)) (gradf z.1))))
    z 0%E).
  apply/partial_function_zero_extension_graph.
  case: (pselect (0 < f z.1 < 0+h))=> [on_shell|off_shell]; last by right.
  left; split; first exact: on_shell.
  rewrite real_total_integrand_graph; congr (_%:E).
  case: (pselect (spt g z.1))=> [gx|off_g].
  - have in_U := O_U _ (g_O _ gx).
    have projected : (set_val z.2 : Hom E E) (g z.1) = theta (N z.1) *: z.1.
      rewrite /g linearZ.
      change (theta (N z.1) *: (set_val z.2 : Hom E E) z.1 = theta (N z.1) *: z.1).
      by rewrite (tangent_z in_U).
    rewrite projected (bilZl (inner_bilinear IP))
      -(gradient z.1 (g_O _ gx) z.1) (homogeneous z.1 gx).
    by rewrite scaler0.
  - have zero : g z.1 = 0.
      apply: contrapT=> not_zero; apply: off_g; apply: subset_closure.
      exact: not_zero.
    by rewrite zero linear0 (bil0l (inner_bilinear IP)).
have ell0 : ell = 0.
  case: (eqVneq ell 0)=> // nonzero.
  have eps0 : 0 < `|ell|/2 by rewrite divr_gt0 ?normr_gt0 ?ltr0n.
  have lim : (fun h : R => (h^-1*I h : R^o)) h @[h --> 0^'+] --> (ell : R^o) := limit.
  move/(@cvgrPdist_lt R R^o): lim=> /(_ _ eps0) near_ell.
  have [d' d'0 close] := slice_right_near near_ell.
  pose h := Num.min d d'/2.
  have small : 0 < Num.min d d' by rewrite lt_min stationary_d d'0.
  have h0 : 0 < h by rewrite /h divr_gt0 ?ltr0n.
  have hm : h < Num.min d d' by rewrite /h ltr_pdivrMr ?ltr0n // -{1}(mulr1 (Num.min d d')) ltr_pM2l ?ltr1n.
  have /andP [hd hd'] : (h < d) && (h < d') by move: hm; rewrite lt_min.
  have in_range : 0 < h < d by rewrite h0 hd.
  have distance := close h (andb_true_intro (conj h0 hd')).
  rewrite (shell_zero h in_range) mulr0 subr0 in distance.
  have nonneg := normr_ge0 ell; lra.
by split=> //; rewrite a0 ell0 addr0 in balance.
Qed.

End ConicalSuperlevelVariation.
