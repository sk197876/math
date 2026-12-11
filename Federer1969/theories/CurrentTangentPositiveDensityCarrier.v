(** Federer (1969), 4.3.17(1), p. 457. On the positive upper
    density set of a compact rectifiable current, Hausdorff
    measure is dominated by the actual variation. The literal
    finite density and orienting field are defined there almost
    everywhere by 4.1.28 and 4.1.7. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology functions.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric HilbertFormCompactness ExteriorGrading CurrentSpaces
  CurrentDomain CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws EuclideanFullDomainMeasure
  CurrentOrientationSealed CurrentOrientationAlmost NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MetricDensities ExtendedRealOrderTopology HausdorffMeasure
  NuRepresentativeMetricDensity
  IntegralCurrentClassesUP MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureDensityUP MeasureDensity
  NonnegativeDensitySetLowerBound
  MeasurePushforward PartialFunctionUP SummableRealFunctionUP
  MeasureSplit PartialFunctionBasic PartialFunctionExtensionality.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentPositiveDensityCarrier.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation V := (exterior_power X m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation Rep := (@is_integration_representable_current R h2 n m
  Full hFull).
Local Notation H := (@hausdorff_measure R IT m).
Variable T : C.
Hypothesis hT : Rep T.
Local Notation Gamma := (@CurrentOpenAmbientVariation.value
  R h2 n m Full hFull T hT).
Local Notation O := (@CurrentOrientation.value R h2 n m Full hFull T hT).
Local Notation E := [set x : XT | (0 < @upper_metric_density R XT m Gamma x)%E].
Local Notation a x := (@euclidean_full_domain_point R n x).

(** Source for [current_tangent_positive_density_dominated]: the
    pointwise integer mass on the positive-density set used in
    Federer 4.3.17(1), p. 457, by the density law in 4.1.28. *)
Lemma current_tangent_positive_density_dominated (hm : (0 < m)%N) :
  @is_rectifiable_current R h2 n Full hFull m T ->
  forall A : set X, A `<=` E -> (H A <= Gamma A)%E.
Proof.
move=> hTR A hAE.
have [B [k [_ [_ [_ [eGamma hD]]]]]] :=
  @nu_rectifiable_positive_integer_amplitude R h2 n m Full hFull hm T hT hTR.
have hH := @hausdorff_measure_is_measure R IT m.
have hGamma := @current_open_ambient_variation_measure R h2 n m Full hFull T hT.
pose P := [set x | partial_function_graph (@metric_density R XT m Gamma) x
  ((k x)%:R)%:E].
have hNull := @measure_null_subset R IT H hH (A `&` ~` P) (~` P)
  (fun x hx => hx.2) hD.
have hCover : A `<=` (A `&` P) `|` (A `&` ~` P).
  move=> x hx; have [hxP|hxP] := pselect (P x); by [left|right; split].
have hH0 := @measure_binary_cover R IT H hH A (A `&` P) (A `&` ~` P) hCover.
rewrite hNull adde0 in hH0.
apply: le_trans hH0 _.
pose weight (x : X) := ((k x)%:R : R)%:E.
have eW : @partial_function_total X (extended_real_line R) weight =
    @real_total_integrand R X (fun x => (k x)%:R).
  apply: (@partial_function_graph_extensionality X (extended_real_line R))
    => x z.
  by rewrite real_total_integrand_graph.
have hG : is_measure_density H (partial_function_total weight) Gamma.
  rewrite eW eGamma; exact: measure_with_density_laws.
have hK0 x : (0 <= weight x)%E by rewrite /weight lee_fin ler0n.
have hK1 x : (A `&` P) x -> (1 <= weight x)%E.
  move=> [hx hxP]; rewrite /weight.
  have /= [eU _] := (metric_density_graph _ _ _ _).1 hxP.
  have h := hAE x hx.
  change (is_true ((0 < @upper_metric_density R XT m Gamma x)%E)) in h.
  move: h; rewrite eU lte_fin ltr0n=> hK.
  by rewrite lee_fin ler1n.
have h1 := @nonnegative_density_set_lower_bound R X H Gamma hH _
  (A `&` P) 1 hG hK0 ltr01 hK1.
rewrite mul1e in h1.
exact: le_trans h1 (@measure_mono R XT Gamma hGamma (A `&` P) A
  (fun x hx => hx.1)).
Qed.

(** Source for [current_tangent_positive_density_defined]:
    the positive-density set in Federer 4.3.17(1), p. 457,
    has the actual finite integer amplitude and actual signed
    orientation at Hausdorff almost every point. *)
Lemma current_tangent_positive_density_defined (hm : (0 < m)%N) :
  @is_rectifiable_current R h2 n Full hFull m T ->
  measure_almost_everywhere_on H E [set x : X |
    exists q : nat, exists v : V,
      (0 < q)%N /\
      partial_function_graph (@metric_density R XT m Gamma) x (q%:R)%:E /\
      partial_function_graph O (a x) v].
Proof.
move=> hTR.
have [B [k [_ [_ [_ [_ hDensity]]]]]] :=
  @nu_rectifiable_positive_integer_amplitude R h2 n m Full hFull hm T hT hTR.
have hH := @hausdorff_measure_is_measure R IT m.
have hMu := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m Full hFull T hT)).
have hGamma := @current_open_ambient_variation_measure R h2 n m Full hFull T hT.
pose D := [set x | exists v, partial_function_graph O (a x) v].
have hConull := @current_orientation_domain_conull R h2 n m Full hFull T hT.
have hBad : Gamma (~` D) = 0%E.
  rewrite current_open_ambient_variation_actual /measure_pushforward.
  apply: (measure_null_subset hMu _ hConull)=> z hz [v hv].
  apply: hz; exists v.
  have eZ : a (set_val z) = z by apply: val_inj.
  by rewrite eZ.
have hBadH : H (E `&` ~` D) = 0%E.
  have h1 := @current_tangent_positive_density_dominated hm hTR
    (E `&` ~` D) (fun x hx => hx.1).
  have h2' := @measure_mono R XT Gamma hGamma (E `&` ~` D) (~` D)
    (fun x hx => hx.2).
  rewrite hBad in h2'.
  apply/eqP; rewrite eq_le (measure_nonnegative hH) andbT.
  exact: le_trans h1 h2'.
pose P := [set x | partial_function_graph (@metric_density R XT m Gamma) x
  ((k x)%:R)%:E].
apply: (measure_null_subset hH _ (measure_null_union hH hDensity hBadH))
  => x [hx hNot].
case: (pselect (P x))=> hxP; last by left.
case: (pselect (D x))=> [[v hv]|hxD]; last by right; split.
exfalso; apply: hNot.
exists (k x), v; split; last by split.
have /= [eU _] := (metric_density_graph _ _ _ _).1 hxP.
change (is_true ((0 < @upper_metric_density R XT m Gamma x)%E)) in hx.
by move: hx; rewrite eU lte_fin ltr0n.
Qed.
End CurrentTangentPositiveDensityCarrier.
