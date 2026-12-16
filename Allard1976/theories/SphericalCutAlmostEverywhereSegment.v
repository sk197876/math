(** Allard and Almgren (1976), Section 3, proof following (6).
    The reciprocal-density weight gives a two-point spherical cut
    on arbitrarily small scales at almost every support point. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric RealMetricBackground
  MetricClosedBalls CompactMetricBounded CompactSetDistanceProfile CoveringFamilyUP HausdorffMeasure MeasureUP MeasureBasic MeasureSupport RadonSupport
  MeasureAlmostUP MeasureAlmostBasic MeasureRestriction PositiveRadiusLimits PartialFunctionUP MeasureDerivationContext CenteredBallRelations MetricDensities
  MeasurableFunctionUP PartialExtendedOrderLoci MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness MeasureSubsetIntegral
  PartialZeroExtension SummableRealFunctionUP MeasureDensity LocallyFiniteDensityClass CoveringFamilyLaws.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional.
From Allard1976 Require Import SphericalCutAtDensityOne SphericalCutNormalizedLowerDensity SphericalCutNormalizedUpperDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SphericalCutAlmostEverywhereSegment.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n 1).
Local Notation G := (projection_grassmann R n 1).
Local Notation pi := (@grassmann_bundle_point R n 1).
Local Notation B a r := (@metric_open_ball R X a r).
Local Notation H := (@hausdorff_measure R X 1).
Variables (V : set GB -> \bar R) (theta : X -> R).
Local Notation mu := (varifold_weight V).
Local Notation S := (measure_support mu).
Local Notation h := (real_total_integrand (fun x => (theta x)^-1)).
Local Notation nu := (measure_with_density mu h).
Local Notation cut a r := (measure_restrict V (pi @^-1` B a r)).

Theorem allard_almgren_3_almost_everywhere_small_segment :
  is_varifold V -> total_first_variation V setT=0%E ->
  is_measure_derivation_context mu (@centered_closed_ball_relation R X) ->
  is_measure_measurable_function mu h ->
  (forall A, metric_set_bounded A -> measure_measurable mu A -> exists v : R, is_measure_subset_integral mu A h v%:E) ->
  (forall x, 0 <= theta x) -> (forall x, S x -> 0 < theta x) ->
  (forall x, S x -> partial_function_graph (metric_density 1 mu) x (theta x)%:E) ->
  (forall x, S x -> exists D, 0 < D /\ forall r, 0 < r < D -> ((theta x*(2*r))%:E <= mu (B x r))%E) ->
  (forall a t, S a -> theta a < t -> exists d, 0 < d /\ forall x, S x -> B a d x -> theta x <= t) ->
  measure_almost_everywhere mu [set a | forall s0 : R, 0 < s0 ->
    exists (r : real_line_metric R) (x y : X) (d : R) (T : G),
      0 < r < s0 /\ x != y /\ 0 < d /\ (set_val T : Hom E E) (y-x) = y-x /\
      forall A : set GB,
      cut a r A = (d%:E * H ([set (x+t*:(y-x) : X)%R | t in [set t : R | (0 < t < 1)%R]] `&`
        (fun z : X => ((z,T) : GB)) @^-1` A))%E].
Proof.
move=> is_V stationary context measured locally_integrable theta0 positive original lower upper.
have [measure_mu radon_mu] := allard_3_1 is_V.
have full_support : measure_almost_everywhere mu S := radon_support_complement_null measure_mu radon_mu.
have original_ae : measure_almost_everywhere mu [set x | 0 < theta x /\ partial_function_graph (metric_density 1 mu) x (theta x)%:E].
  exact: (@measure_almost_everywhere_mono R X mu measure_mu _ _ (fun x Hx => conj (positive x Hx) (original x Hx)) full_support).
have upper_ae := @allard_almgren_3_normalized_upper_density_almost_everywhere R X mu theta
  context measured locally_integrable original_ae.
have density := measure_with_density_laws mu h.
have density_positive : measure_almost_everywhere mu (partial_extended_nonnegative_locus h).
  apply: (@measure_almost_everywhere_mono R X mu measure_mu _ _ _ full_support)=> x Hx.
  exists (theta x)^-1%:E; split; first by rewrite real_total_integrand_graph.
  by rewrite lee_fin invr_ge0.
have bounded_finite A : metric_set_bounded A -> measure_measurable mu A -> (nu A < +oo)%E.
  move=> bounded measurable.
  have [v integral] := locally_integrable A bounded measurable.
  have value : nu A = v%:E.
    rewrite (density A) /measure_subset_upper_integral.
    exact: (@measure_upper_integral_unique R X mu _ _ _ (measure_upper_integral_specification mu _) integral.2.1).
  by rewrite value ltry.
have nu_data := @locally_finite_density_is_derivation_measure R X mu nu h
  (derivation_context_measure context) density measured density_positive bounded_finite.
have finite_compact K : compact K -> (nu K < +oo)%E.
  move=> compact_K.
  case: (pselect (K !=set0))=> [nonempty | empty].
  - pose C : compact_metric_set X := exist _ K (mem_set (conj compact_K nonempty)).
    exact: (@derivation_measure_bounded_finite R X nu nu_data K (compact_metric_diameter_finite C)).
  have K0 : K = set0 by apply/seteqP; split=> x Hx; [exact: (empty (ex_intro _ x Hx)) | exfalso; exact Hx].
  by rewrite K0 (measure_empty (derivation_measure_law nu_data)) ltry.
have lower_all a : S a -> (1 <= positive_radius_lower_limit (fun r => (nu (B a r)*(2*r)^-1%:E)%E))%E.
  move=> Ha; have [D [D0 bound]] := lower a Ha.
  exact: (@allard_almgren_3_normalized_lower_density R X mu S theta a D measure_mu full_support Ha theta0 positive
    D0 bound (fun t Ht => upper a t Ha Ht)).
apply: (@measure_almost_everywhere_mono R X mu measure_mu _ _ _
  (measure_almost_everywhere_and measure_mu full_support upper_ae))=> a [Ha upper_a] s0 s00.
exact: (@allard_almgren_3_segment_at_density_one R n V nu a is_V stationary Ha
  (derivation_measure_law nu_data) (derivation_measure_borel_regular nu_data) finite_compact lower_all upper_a s0 s00).
Qed.

End SphericalCutAlmostEverywhereSegment.
