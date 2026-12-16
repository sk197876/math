(** Allard and Almgren (1976), 3(2)--(4), p. 90. Normalize
    the weight by the reciprocal density on the stationary
    open set. The differentiation of the bounded reciprocal
    uses the whole finite weight of the larger spherical cut. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric Hom
  CoveringFamilyUP HausdorffMeasure PositiveRadiusLimits MeasureUP MeasureBasic BorelRegularMeasureUP
  MeasureRestriction MeasureAlmostUP MeasureAlmostBasic RadonMeasureUP MeasureSupport RadonSupport RealMetricBackground
  MeasureDerivationContext CenteredBallRelations MetricDensities MetricClosedBalls
  MeasureDensity MeasureDerivates NonnegativeDensityOriginalDerivate
  BoundedRealDensityMeasure LocallyFiniteDensityClass FiniteMeasureBoundedNorm
  VectorDaniellPairingMeasurability MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  PartialFunctionUP MeasureIntegralUP MeasureSubsetIntegral MeasurableFunctionUP SummableRealFunctionUP CoveringFamilyLaws.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRadonMeasures AllardFirstVariationFunctional.
From Allard1976 Require Import SphericalCutOnStationaryOpen SphericalCutNormalizedLowerDensity
  SphericalCutNormalizedUpperDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SphericalCutLocalNormalization.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n 1).
Local Notation G := (projection_grassmann R n 1).
Local Notation pi := (@grassmann_bundle_point R n 1).
Local Notation Ball := (@metric_open_ball R X).
Local Notation H := (@hausdorff_measure R X 1).
Variables (V : set GB -> \bar R) (U : set X) (theta : X -> R).
Local Notation mu := (varifold_weight V).
Local Notation S := (measure_support mu).
Local Notation h := (real_total_integrand (fun x => (theta x)^-1)).
Local Notation nu := (measure_with_density mu h).
Local Notation cut a r := (measure_restrict V (pi @^-1` Ball a r)).
Local Notation ratio a t := ((nu (Ball a t)*(2*t)^-1%:E)%E).
Local Notation B := (@centered_closed_ball_relation R X).

Theorem allard_almgren_3_almost_everywhere_normalized_segments :
  is_varifold V -> open U -> (total_first_variation V setT < +oo)%E -> total_first_variation V U=0%E ->
  (mu setT < +oo)%E -> is_measure_derivation_context mu B ->
  is_measure_measurable_function mu h -> (forall x, 1 <= theta x) ->
  (forall x, U x -> S x -> partial_function_graph (metric_density 1 mu) x (theta x)%:E) ->
  (forall x, U x -> S x -> exists D, 0 < D /\
    forall r, 0 < r < D -> ((theta x*(2*r))%:E <= mu (Ball x r))%E) ->
  (forall a t, U a -> S a -> theta a < t -> exists d, 0 < d /\
    forall x, S x -> Ball a d x -> theta x <= t) ->
  measure_almost_everywhere_on mu U [set a | forall s : R, 0 < s ->
    exists (r : real_line_metric R) (x y : X) (d : R) (T : G),
      0 < r < s /\ Ball a r `<=` U /\ x != y /\ 0 < d /\ (set_val T : Hom E E) (y-x)=y-x /\
      forall A : set GB, cut a r A =
        (d%:E * H ([set (x+t*:(y-x):X)%R | t in [set t : R | (0 < t < 1)%R]] `&`
          (fun z : X => ((z,T) : GB)) @^-1` A))%E].
Proof.
move=> is_V open_U finite_V stationary finite_mu context measured theta1 original lower upper.
have [measure_mu radon_mu] := allard_3_1 is_V.
have full_support := radon_support_complement_null measure_mu radon_mu.
have theta_positive x := lt_le_trans ltr01 (theta1 x).
have theta0 x := ltW (theta_positive x).
have h_range x : (0 <= (theta x)^-1 <= 1)%R.
  apply/andP; split; first by rewrite invr_ge0.
  by rewrite -[1 in X in _<=X]invr1 (lef_pV2 (theta_positive x) ltr01); exact: theta1.
have h0 := @unit_real_density_measure_nonnegative R X mu measure_mu (fun x => (theta x)^-1) h_range.
have mass_fin : mu setT \is a fin_num by rewrite ge0_fin_numE ?measure_nonnegative.
have mass_value : mu setT = (fine (mu setT))%:E by rewrite fineK.
have hConstant := @finite_measure_constant_integral R X mu measure_mu (fine (mu setT)) 1 mass_value.
have constant : is_measure_integral mu (real_total_integrand (fun _ : X => (1:R))) (1*fine (mu setT))%:E.
  apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ hConstant)=>x z.
  change ((1:R)%:E=z <-> partial_function_graph (real_total_integrand (fun _ : X => (1:R))) x z).
  by rewrite real_total_integrand_graph.
have absolute_bound x : `|(theta x)^-1| <= 1.
  have [nonnegative upper_bound] := andP (h_range x).
  by rewrite ger0_norm.
have [v [integral _]] := @real_total_dominated_integral R X mu measure_mu (fun x => (theta x)^-1)
  (fun _ => 1) (1*fine (mu setT)) measured constant absolute_bound.
have summable : summable_real_functions mu (fun x => (theta x)^-1) by exists v.
have density := measure_with_density_laws mu h.
have bounded_finite A : metric_set_bounded A -> measure_measurable mu A -> (nu A < +oo)%E.
  move=> _ measurable.
  exact: le_lt_trans (@unit_real_density_measure_bound R X mu measure_mu radon_mu (fun x => (theta x)^-1)
    h_range A) (le_lt_trans (measure_mono measure_mu (subsetT A)) finite_mu).
have nu_data := @locally_finite_density_is_derivation_measure R X mu nu h
  (derivation_context_measure context) density measured h0 bounded_finite.
have measure_nu := derivation_measure_law nu_data.
have finite_compact K : compact K -> (nu K < +oo)%E.
  by move=> _; exact: (le_lt_trans (@unit_real_density_measure_bound R X mu measure_mu radon_mu
    (fun x => (theta x)^-1) h_range K) (le_lt_trans (measure_mono measure_mu (subsetT K)) finite_mu)).
have derivative := @summable_nonnegative_density_original_derivate R X mu B (fun x => (theta x)^-1)
  context summable (fun x => (andP (h_range x)).1).
have upper_ae : measure_almost_everywhere_on mu U [set a | (positive_radius_upper_limit (fun t => ratio a t) <= 1)%E].
  apply/(@measure_almost_everywhere_on_implication R X mu U _).
  apply: (@measure_almost_everywhere_mono R X mu measure_mu _ _ _
    (measure_almost_everywhere_and measure_mu full_support derivative)).
  move=> a [Sa diff] Ua.
  exact (@allard_almgren_3_normalized_upper_density_of_derivate R X mu nu a (theta a)
    (derivation_context_measure context) measure_nu (theta_positive a) (original a Ua Sa) diff).
have lower_all a : U a -> S a -> (1 <= positive_radius_lower_limit (fun t => ratio a t))%E.
  move=> Ua Sa; have [D [D0 bound]] := lower a Ua Sa.
  exact: (@allard_almgren_3_normalized_lower_density R X mu S theta a D measure_mu full_support Sa theta0
    (fun x _ => theta_positive x) D0 bound (fun t Ht => upper a t Ua Sa Ht)).
exact: (@allard_almgren_3_almost_everywhere_small_segment_on_stationary_open R n V nu U
  is_V open_U finite_V stationary measure_nu (derivation_measure_borel_regular nu_data) finite_compact lower_all upper_ae).
Qed.

End SphericalCutLocalNormalization.
