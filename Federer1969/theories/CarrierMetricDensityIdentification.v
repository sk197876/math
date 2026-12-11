(** Federer (1969), 4.1.28, pp. 385–386:
    the final variation identity uses the
    actual metric density on the whole
    ambient space. On the original carrier
    its value is the already proved
    weight; off that carrier, 2.10.19(4),
    p. 181, gives density zero almost
    everywhere for spherical, hence Hausdorff measure. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction MeasureRestrictionSupport MeasureDensityUP MeasureDensityMeasurable
  MeasureDensityNullSets MeasureDensityTransfer MeasureNullModification
  MeasureDensity DensitySupportedRestriction
  BorelRegularMeasureUP HausdorffMeasure HausdorffSphericalComparison
  SphericalMetricDensityTheorems MetricDensities PartialFunctionUP PartialFunctionBasic
  PartialExtendedOrderLoci
  SummableRealFunctionUP TotalScalarCutoff.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [carrier_metric_density_identification]: the
    last identity of 4.1.28, p. 385,
    from its carrier formula on p. 386.
    The density is Federer's original partial
    metric-density function, with its original domain.
    No default value at an undefined
    density point is introduced. *)
Theorem carrier_metric_density_identification (R : realType) (X : metricType R) m
    (nu : set X -> \bar R) (B : set X) (k : X -> R) :
  let H := @hausdorff_measure R X m in
  is_measure nu -> is_borel_regular_measure nu -> (nu setT < +oo)%E ->
  measure_measurable H B -> (forall x, 0 <= k x) ->
  is_measure_density (measure_restrict H B) (real_total_integrand k) nu ->
  measure_almost_everywhere (measure_restrict H B) [set x |
    partial_function_graph (@metric_density R X m nu) x (k x)%:E] ->
  is_measure_density H (@metric_density R X m nu) nu.
Proof.
move=> H hNu hRegular hFinite hB hNonnegative hDensity hOn.
have hH := @hausdorff_measure_is_measure R X m.
pose mu := measure_restrict H B.
have hMu : is_measure mu := measure_restrict_is_measure hH B.
have hPositive : measure_almost_everywhere mu
    (partial_extended_nonnegative_locus (real_total_integrand k)).
  apply: (measure_almost_everywhere_mono hMu _ (measure_almost_everywhere_true hMu))
    => x _.
  exists (k x)%:E; split; first by rewrite real_total_integrand_graph.
  by rewrite lee_fin.
have hBNu : measure_measurable nu B.
  exact: (@measure_density_preserves_measurable_sets R X mu nu hMu
    (real_total_integrand k) B hDensity hPositive (measure_restrict_support_measurable hH B)).
have hOutside : nu (~` B) = 0%E.
  apply: (@measure_density_null_set R X mu nu hMu _ _ hDensity).
  change (H (B `&` ~` B) = 0%E).
  rewrite setICr; exact: (measure_empty hH).
have hRestricted : measure_restrict nu B = nu.
  apply: funext => A; rewrite /measure_restrict.
  apply: (@measure_null_modification_value R X nu hNu _ _ (~` B) hOutside)
    => x hNot.
  have hBx : B x by apply: contrapT => hNotB; exact: hNot hNotB.
  split; [by move=> [_ hx]|by move=> hx; split].
have hBFinite : (nu B < +oo)%E.
  exact: le_lt_trans (measure_mono hNu (subsetT B)) hFinite.
have hOffS := @federer_2_10_19_4 R X m nu B hNu hRegular hBNu hBFinite.
rewrite hRestricted in hOffS.
pose Zero := [set x | partial_function_graph (@metric_density R X m nu) x 0%E].
have hOffH : measure_almost_everywhere_on H (~` B) Zero.
  have hBound := @hausdorff_measure_le_spherical_measure R X m ((~` B) `\` Zero).
  change (@spherical_measure R X m ((~` B) `\` Zero) = 0%E) in hOffS.
  change (@hausdorff_measure R X m ((~` B) `\` Zero) = 0%E).
  rewrite hOffS in hBound.
  apply/eqP; by rewrite eq_le hBound (measure_nonnegative hH).
pose f := total_scalar_cutoff B k.
have hFOn x (hx : B x) : f x = k x := total_scalar_cutoff_on k hx.
have hFOff x (hx : ~B x) : f x = 0 := total_scalar_cutoff_off k hx.
have hDensityF : is_measure_density H (real_total_integrand f) nu.
  pose rho := measure_with_density H (real_total_integrand f).
  have hRho : is_measure_density H (real_total_integrand f) rho :=
    measure_with_density_laws H (real_total_integrand f).
  have hPsi : is_measure_density mu (real_total_integrand f) rho.
    apply: (@supported_density_restricted_reference R X H rho hH
      (real_total_integrand f) B hRho hB) => x hx.
    apply/(real_total_integrand_graph f x 0%E); by rewrite (hFOff x hx).
  have hCarried : measure_almost_everywhere mu B.
    change (H (B `&` ~` B) = 0%E).
    rewrite setICr; exact: (measure_empty hH).
  have hSame : measure_almost_equal mu (real_total_integrand k) (real_total_integrand f).
    apply: (measure_almost_everywhere_mono hMu _ hCarried) => x hx.
    exists (k x)%:E; split; apply/real_total_integrand_graph; last by rewrite (hFOn x hx).
    reflexivity.
  have hNuF := measure_density_almost_equal hMu hDensity hSame.
  move=> A; exact: eq_trans (measure_density_unique hNuF hPsi A) (hRho A).
have hOnH : measure_almost_everywhere_on H B [set x |
    partial_function_graph (@metric_density R X m nu) x (k x)%:E].
  exact: hOn.
have hAlmost : measure_almost_equal H (real_total_integrand f) (@metric_density R X m nu).
  apply: (measure_almost_everywhere_mono hH _
    (measure_almost_everywhere_and hH
      ((measure_almost_everywhere_on_implication H B _).1 hOnH)
      ((measure_almost_everywhere_on_implication H (~` B) Zero).1 hOffH))) => x [hAt hZero].
  case: (pselect (B x)) => hBx.
  - exists (k x)%:E; split.
    + by rewrite real_total_integrand_graph hFOn.
    + exact: hAt hBx.
  - exists 0%E; split.
    + by rewrite real_total_integrand_graph hFOff.
    + exact: hZero hBx.
exact (@measure_density_almost_equal R X H nu hH (real_total_integrand f)
  (@metric_density R X m nu) hDensityF hAlmost).
Qed.
