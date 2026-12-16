(** Menne (2009), proof of 2.5 by the variant of Allard 8.3, p. 256.
    Apply Allard 4.10(1) to the negative radius and bound the
    two integrals supplied by that formula. The variation of the
    open-ball restriction on each admissible test is bounded
    by the original variation on the open ball plus the
    derivative of the open-ball mass. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  Hom RealNormUP RealMetricBackground NormDifferentialUP NormRegularity InnerProductLaws InnerNormDifferential
  HilbertFormCompactness DifferentialGradientUP CoveringFamilyUP MetricClosedBalls MetricSubsetBackground
  TopologicalBorel CountableOrderIntervals RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP
  MeasureUP MeasureBasic MeasurePushforward PushforwardMeasurableSets MeasureSubsetIntegral MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureSupport PartialFunctionUP PartialZeroExtension SummableRealFunctionUP
  RealCurveDerivativeUP ContinuousBorelPreimages ExtendedRealOrderTopology.
From Allard Require Import AllardGrassmann AllardVarifolds AllardOrthogonalProjectors
  AllardProjectionGapDecomposition AllardFirstVariation AllardFirstVariationFunctional
  AllardLocalVarifolds AllardLocalFirstVariation AllardLocalFirstVariationRepresentation
  AllardLocalRepresentationCorollaries AllardSliceVariationStatement AllardLocalWeightRegularity
  AllardSuperlevelVariationOpen AllardImageVarifoldMaps.
From Menne2009 Require Import RadialIntegralBounds RadialShellDerivative RadialSuperlevelGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialCutVariation.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation GB := (grassmann_bundle R n k).
Local Notation point := (@grassmann_bundle_point R n k).
Variable U : set X.
Variable V : set (@metric_subset R GB (point @^-1` U)) -> \bar R.
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation variation := (@allard_local_total_first_variation R n k U V).
Local Notation mu := (varifold_weight ambient).
Variables (a : X) (r v : R).
Local Notation B := (metric_open_ball a).
Local Notation f := (fun x : X => (-N (x-a) : R^o)).
Local Notation D x := ((-1:R) *: inner_norm_gradient IP (x-a)).
Local Notation grad x := (-(N (x-a))^-1 *: (x-a)).
Local Notation eta := (@allard_local_eta R n k U V).
Local Notation slice := (allard_superlevel_varifold V f (-r)).
Local Notation spt g := (closure [set x : X | g x <> (0 : E)]).

Theorem menne2009_2_5_radial_cut_test_bound (g : E -> E) (Dg : E -> Hom E E) (C O : set X) :
  0 < r -> open U -> allard_local_varifold V ->
  (forall K : set X, compact K -> K `<=` U -> (variation K < +oo)%E) ->
  continuous (f : X -> real_line_metric R) ->
  is_first_variation_test_field setT g Dg -> (forall x, N (g x) <= 1) ->
  compact C -> C `<=` U -> spt g `<=` interior C ->
  open O -> O `<=` U ->
  U `&` measure_support mu `&` [set x | f x = -r] `&` spt g `<=` O ->
  norm_class_all_orders hN hAbs O f ->
  (forall x, O x -> has_norm_differential N abs O f x (D x)) ->
  (forall x, O x -> is_differential_gradient dot (D x) (grad x)) ->
  (forall s, s <= r -> mu (B s) \is a fin_num) ->
  has_real_curve_derivative (fun s => fine (mu (B s))) r v ->
  ((first_variation (@allard_local_base_cut R n k U slice C) Dg)%:E <= variation (B r)+v%:E)%E.
Proof.
move=> r0 open_U is_V finite_V continuous_f test_g unit_g compact_C C_U support_g
  open_O O_U boundary smooth d_f g_f finite_mass differentiation.
have measure_V := is_V.1.
have measure_ambient := measure_pushforward_is_measure set_val measure_V.
have measure_mu : is_measure mu := allard_local_weight_is_measure is_V.
have measure_variation := allard_local_total_first_variation_is_measure is_V.
have [eta_unit _ _] := (allard_local_etaP open_U is_V finite_V).1.
have [_ [b [ell [delta [I [first delta0 shell limit decomposition]]]]]] :=
  @allard_4_10_1_open_eta R n k U V f (-r) g Dg C O
    (fun x => D x) (fun x => grad x) open_U is_V finite_V
    (fun x _ => continuous_f x) test_g compact_C C_U support_g open_O O_U boundary smooth d_f g_f.
have f_radius x : f x = -mdist a x.
  by rewrite inner_metric_distanceE -inner_normN opprB.
have f_positive x : (-r < f x) = (mdist a x < r).
  by rewrite f_radius ltrN2.
have variation_meas : measure_measurable variation (B r).
  exact: (@slice_local_variation_measurable R n k U V (B r) is_V (@metric_open_ball_open R X a r)).
have first' : is_measure_subset_integral variation (B r)
    (real_total_integrand (fun x => dot (g x) (eta x))) b%:E.
  apply: (@measure_integral_graph_equivalent R X variation _ _ _ _ first)=> x z.
  rewrite real_total_integrand_graph f_positive.
  case: (ltP (mdist a x) r)=> h.
  - have member : B r x := h.
    rewrite (@partial_function_zero_extension_on X (extended_real_line R) 0 (B r) _ x z member)
      real_total_integrand_graph.
    by rewrite mul1r.
  - have outside : ~ B r x by rewrite /metric_open_ball /= ltNge h.
    rewrite (@partial_function_zero_extension_off X (extended_real_line R) 0 (B r) _ x z outside).
    by rewrite mul0r; split=> [<-|->].
have first_bound := @menne2009_2_5_radial_subset_upper R X variation measure_variation
  (B r) (fun x => dot (g x) (eta x)) b variation_meas _ first'.
have first_upper : (b%:E <= variation (B r))%E.
  apply: first_bound=> x _.
  have cauchy := inner_cauchy IP (g x) (eta x).
  apply: le_trans (ler_norm _) (le_trans cauchy _).
  have product := ler_pM (inner_norm_nonnegative IP _) (inner_norm_nonnegative IP _)
    (unit_g x) (eta_unit x).
  by move: product; rewrite mul1r.
pose d := Num.min delta r.
have d0 : 0 < d by rewrite lt_min delta0 r0.
have shell_bound h : 0 < h < d ->
    ((`|I h|)%:E <= mu [set x : X | ((r-h < mdist a x) && (mdist a x < r))%R])%E.
  move=> /andP [h0 hsmall].
  have /andP [hdelta hr] := (ltac:(by move: hsmall; rewrite /d lt_min) : (h < delta) && (h < r)).
  pose A := [set z : GB | -r < f z.1 < -r+h].
  have A_open : open A.
    have ray_open : @open [the topologicalType of R^o] [set t | -r < t < -r+h].
      have -> : [set t : R^o | -r < t < -r+h] = [set t : R^o | -r < t] `&` [set t : R^o | t < -r+h].
        apply/seteqP; split=> t /=.
        - by move/andP=> [above below]; split.
        - by move=> [above below]; apply/andP; split.
      exact: openI (order_strict_upper_ray_open _) (order_strict_lower_ray_open _).
    have cont := continuous_function_composition (@grassmann_bundle_point_continuous R n k) continuous_f.
    exact: ((continuousP _).1 cont _ ray_open).
  have A_meas : measure_measurable ambient A.
    apply: pushforward_measurable_from_preimage.
    apply: (borel_regular_borel_measurable measure_V (radon_borel_regular measure_V is_V.2)).
    apply: open_borel_set.
    exact: ((continuousP _).1 (@metric_subset_inclusion_continuous R GB (point @^-1` U)) A A_open).
  have A_E : ambient A = mu [set x : X | (r-h < mdist a x) && (mdist a x < r)].
    congr (ambient _); apply: funext=> z.
    change (is_true (-r < f z.1 < -r+h) = is_true ((r-h < mdist a z.1) && (mdist a z.1 < r))).
    have inv : -r+h = -(r-h) by rewrite opprB addrC.
    by rewrite f_positive f_radius inv ltrN2 andbC.
  rewrite -A_E.
  have integral := shell h (ltac:(by rewrite h0 hdelta)).
  apply: (@menne2009_2_5_radial_subset_absolute R GB ambient measure_ambient A _ (I h) A_meas _ integral).
  move=> z /andP [_ away].
  have ax : a != (z.1 : E).
    apply/eqP=> eq; move: away.
    rewrite /f -eq subrr inner_norm0 oppr0=> impossible.
    lra.
  have [_ [_ grad_one]] := @menne2009_2_5_radial_derivative R n a z.1 ax.
  have laws := projection_grassmannP z.2.
  have hproj := (allard_projector_nonexpansion (orthogonal_projector_idempotent laws)
    (orthogonal_projector_symmetric laws) (g z.1)).1.
  apply: le_trans (inner_cauchy IP ((set_val z.2 : Hom E E) (g z.1)) (grad z.1)) _.
  by rewrite grad_one mulr1; exact: le_trans hproj (unit_g z.1).
have limit' e : 0 < e -> exists t, 0 < t /\ forall h, 0 < h < t -> `|I h/h-ell| < e.
  move=> e0.
  have near_limit : \forall h \near (0 : R^o)^'+, `|h^-1*I h-ell| < e.
    exact: (cvgr_distC_lt (fun h : R^o => h^-1*I h) ell limit e e0).
  rewrite near_withinE in near_limit.
  have [t t0 interval] := (nbhs_ballP _ _).1 near_limit.
  exists t; split=> // h /andP [h0 h_t].
  have h_ball : ball (0 : R^o) t h.
    change (is_true (`|(0:R)-h| < t)).
    by rewrite sub0r normrN ger0_norm ?ltW.
  by have := interval h h_ball h0; rewrite mulrC.
have ell_bound := @menne2009_2_5_radial_shell_absolute R X a mu measure_mu r v d ell I d0
  (fun h hr => allard_local_weight_borel_measurable is_V (open_borel_set (@metric_open_ball_open R X a (r-h))))
  (fun h hr => finite_mass (r-h) (ltac:(by rewrite lerBlDr lerDl; exact: ltW (andP hr).1)))
  (finite_mass r (lexx _)) differentiation shell_bound limit'.
have result : first_variation (@allard_local_base_cut R n k U slice C) Dg <= b+v.
  have signed := le_trans (ler_norm (-ell)) (ltac:(by rewrite normrN) : `|-ell| <= v).
  lra.
apply: le_trans (_ : ((b+v)%:E <= variation (B r)+v%:E)%E).
- by rewrite lee_fin.
- by rewrite EFinD; exact: leeD first_upper (lexx _).
Qed.

End RadialCutVariation.
