(** Supporting results for Allard (1972), 2.8(5), printed p. 428; blueprint
    al:2.8(5). Let lam and nu be finite Borel regular measures over a metric
    space with nu absolutely continuous with respect to lam. If the k
    dimensional density of lam is one at a point where the derivate
    D(nu, lam, ·) of Federer 2.9.1, p. 153, along centred closed balls equals
    q, then Θ^k(nu, ·) = q there
    ([allard_relative_derivate_metric_density_one]).
    If nu = (H^k ⌞ B) ⌞ g and Θ^k(nu, x) = g(x) for H^k almost all x ∈ B, then
    nu = H^k ⌞ Θ^k(nu, ·) ([allard_carrier_metric_density_identification]).
    Over R^n the Radon–Nikodym theorem of Federer 2.9.2 and 2.9.5–2.9.7,
    pp. 153–156, supplies g
    ([allard_finite_absolute_continuous_density]).

    The first four declarations reproduce supporting results that the
    Federer project has proved for 4.1.28, p. 386, in the modules
    PositiveRadiusFiniteUnitProduct, CenteredFiniteDerivateRadiusLimits,
    RelativeDerivateMetricDensity and CarrierMetricDensityIdentification.
    These modules are not yet in the registered Federer build used by this
    subproject. The copies carry the prefix allard_ and the original proofs.
    They should be replaced by imports once the Federer modules are
    registered. The last declaration adapts Federer's
    [finite_euclidean_absolute_continuous_density], stated over the normed
    metric space of R^n, to its inner metric space. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra.
From Federer Require Import EuclideanInnerProduct InnerMetric PartialFunctionUP
  PartialFunctionExtensionSealed PartialExtendedOrderLoci MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MeasureRestrictionSupport MeasureAbsoluteContinuity BorelRegularMeasureUP
  BorelMeasureAgreement MeasureDerivationContext
  FiniteEuclideanDerivationContext CenteredBallRelations CenteredBallRatioDomain
  NullBallLocus CoveringFiniteLimitBounds CoveringFamilyLaws MetricClosedBalls
  MetricDiameterUP MetricDiameter MetricDensities MetricDensityNumericalBounds
  PositiveRadiusLimits PositiveRadiusLimitBounds
  PositiveRadiusFiniteApproximation PositiveRadiusLowerApproximation
  PositiveRadiusEventualCongruence ExtendedScaledErrorBound MeasureDerivates
  DerivationExistence DerivationMeasurable DerivationDensityRepresentation
  AbsoluteContinuousPart ContinuousPartDecomposition MeasureDensityUP
  MeasureDensity MeasureDensityCover MeasureDensityMeasurable
  MeasureDensityNullSets MeasureDensityTransfer MeasureNullModification
  DensitySupportedRestriction DensityBorelRegular HausdorffMeasure
  HausdorffSphericalComparison SphericalMetricDensityTheorems
  SummableRealFunctionUP TotalScalarCutoff ExtendedRealOrderTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [allard_finite_nonnegative_unit_product_error]: Federer
    4.1.28, p. 386; copy of Federer's
    [finite_nonnegative_unit_product_error]: if 0 ≤ a, u, v, 0 < t ≤ 1,
    |u - a| ≤ t and |v - 1| ≤ t, then |u v - a| ≤ (a + 2) t. Supporting
    lemma. *)
Lemma allard_finite_nonnegative_unit_product_error (R : realType)
  (a u v t : R) :
  (0 <= a)%R -> (0 <= u)%R -> (0 <= v)%R ->
  (0 < t <= 1)%R -> (a-t <= u <= a+t)%R ->
  (1-t <= v <= 1+t)%R ->
  (a-(a+2)*t <= u*v <= a+(a+2)*t)%R.
Proof.
move=> hA hU hV /andP[hT hT1] /andP[hUL hUU] /andP[hVL hVU].
have hOneLower : (0 <= 1-t)%R by lra.
have hOneUpper : (0 <= 1+t)%R by lra.
have hLower1 := ler_wpM2l hU hVL.
have hLower2 := ler_wpM2r hOneLower hUL.
have hUpper1 := ler_wpM2l hU hVU.
have hUpper2 := ler_wpM2r hOneUpper hUU.
have hSquare : (t*t <= t)%R.
  have h := ler_wpM2l (ltW hT) hT1; by rewrite mulr1 in h.
apply/andP; split; nra.
Qed.

(** Source for [allard_positive_radius_finite_unit_product]: Federer
    4.1.28, p. 386; copy of Federer's [positive_radius_finite_unit_product]:
    if f, g ≥ 0, f(r) → a and g(r) → 1 as r → 0+, then f(r) g(r) → a.
    Supporting lemma. *)
Theorem allard_positive_radius_finite_unit_product (R : realType)
    (f g : R -> \bar R) (a : R) :
  (0 <= a)%R ->
  (forall r, (0 < r)%R -> 0 <= f r) ->
  (forall r, (0 < r)%R -> 0 <= g r) ->
  positive_radius_upper_limit f = a%:E ->
  positive_radius_lower_limit f = a%:E ->
  positive_radius_upper_limit g = 1 ->
  positive_radius_lower_limit g = 1 ->
  positive_radius_upper_limit (fun r => f r*g r) = a%:E /\
  positive_radius_lower_limit (fun r => f r*g r) = a%:E.
Proof.
move=> hA hF hG hFU hFL hGU hGL.
have hSmall (e : R) (hE : (0 < e)%R) :
    exists d : R, (0 < d)%R /\ forall r, (0 < r < d)%R ->
      (a-e)%R%:E <= f r*g r /\ f r*g r <= (a+e)%R%:E.
  pose t := Num.min 1%R (e/(a+3))%R.
  have hDen : (0 < a+3)%R by lra.
  have hT : (0 < t)%R by rewrite /t lt_min ltr01 divr_gt0.
  have hT1 : (t <= 1)%R by rewrite /t ge_min lexx.
  have hTE : (t <= e/(a+3))%R by rewrite /t ge_min lexx orbT.
  have hScaled := ler_wpM2r (ltW hDen) hTE.
  rewrite divfK ?gt_eqF // in hScaled.
  have hGap : ((a+2)*t <= e)%R by nra.
  have hFUpper : positive_radius_upper_limit f <= a%:E by rewrite hFU.
  have hFLower : a%:E <= positive_radius_lower_limit f by rewrite hFL.
  have hGUpper : positive_radius_upper_limit g <= 1%R%:E by rewrite hGU.
  have hGLower : 1%R%:E <= positive_radius_lower_limit g by rewrite hGL.
  have [dFU [hDFU hFUpperSmall]] :=
    positive_radius_upper_finite_approximation hFUpper hT.
  have [dFL [hDFL hFLowerSmall]] :=
    positive_radius_lower_finite_approximation hFLower hT.
  have [dGU [hDGU hGUpperSmall]] :=
    positive_radius_upper_finite_approximation hGUpper hT.
  have [dGL [hDGL hGLowerSmall]] :=
    positive_radius_lower_finite_approximation hGLower hT.
  pose d := Num.min (Num.min dFU dFL) (Num.min dGU dGL).
  have hD : (0 < d)%R by rewrite /d !lt_min hDFU hDFL hDGU hDGL.
  exists d; split=> // r /andP[hR hRD].
  have hDF : (d <= Num.min dFU dFL)%R by rewrite /d ge_min lexx.
  have hDG : (d <= Num.min dGU dGL)%R by rewrite /d ge_min lexx orbT.
  have hRFU : (0 < r < dFU)%R.
    apply/andP; split=> //; apply: lt_le_trans hRD _.
    apply: le_trans hDF _; by rewrite ge_min lexx.
  have hRFL : (0 < r < dFL)%R.
    apply/andP; split=> //; apply: lt_le_trans hRD _.
    apply: le_trans hDF _; by rewrite ge_min lexx orbT.
  have hRGU : (0 < r < dGU)%R.
    apply/andP; split=> //; apply: lt_le_trans hRD _.
    apply: le_trans hDG _; by rewrite ge_min lexx.
  have hRGL : (0 < r < dGL)%R.
    apply/andP; split=> //; apply: lt_le_trans hRD _.
    apply: le_trans hDG _; by rewrite ge_min lexx orbT.
  have hFR0 := hF r hR.
  have hGR0 := hG r hR.
  have hFRUpper := hFUpperSmall r hRFU.
  have hFRLower := hFLowerSmall r hRFL.
  have hGRUpper := hGUpperSmall r hRGU.
  have hGRLower := hGLowerSmall r hRGL.
  have hFRFinite : f r \is a fin_num.
    rewrite (ge0_fin_numE hFR0).
    exact: le_lt_trans hFRUpper (ltry _).
  have hGRFinite : g r \is a fin_num.
    rewrite (ge0_fin_numE hGR0).
    exact: le_lt_trans hGRUpper (ltry _).
  have hFRValue : f r = (fine (f r))%:E by rewrite fineK.
  have hGRValue : g r = (fine (g r))%:E by rewrite fineK.
  rewrite hFRValue lee_fin in hFR0 hFRUpper hFRLower.
  rewrite hGRValue lee_fin in hGR0 hGRUpper hGRLower.
  have hTRange : (0 < t <= 1)%R by apply/andP; split.
  have hFRange : (a-t <= fine (f r) <= a+t)%R by apply/andP; split.
  have hGRange : (1-t <= fine (g r) <= 1+t)%R by apply/andP; split.
  have /andP[hProductLower hProductUpper] :=
    allard_finite_nonnegative_unit_product_error hA hFR0 hGR0 hTRange hFRange
      hGRange.
  rewrite hFRValue hGRValue -EFinM; split; rewrite lee_fin; lra.
have hUpper : positive_radius_upper_limit (fun r => f r*g r) <= a%:E.
  apply: (@extended_upper_bound_from_scaled_errors R
    (positive_radius_upper_limit (fun r => f r*g r)) a 1%R (@ler01 R)) => e hE.
  have [d [hD hAt]] := hSmall e hE.
  rewrite mul1r.
  apply: (@positive_radius_upper_eventual_bound R (fun r => f r*g r)
    (a+e)%R%:E d hD) => r hR.
  exact: (hAt r hR).2.
have hLower : a%:E <= positive_radius_lower_limit (fun r => f r*g r).
  apply: positive_radius_lower_approximate_bound => e hE.
  have [d [hD hAt]] := hSmall e hE.
  exists d; split=> // r hR; exact: (hAt r hR).1.
have hOrder := positive_radius_limits_ordered (fun r => f r*g r).
split; apply/eqP; rewrite eq_le; apply/andP; split.
- exact hUpper.
- exact: le_trans hLower hOrder.
- exact: le_trans hOrder hUpper.
- exact hLower.
Qed.

(** Source for [allard_centered_finite_derivate_radius_limits]: Federer
    2.9.1, p. 153, and 4.1.28, p. 386; copy of Federer's
    [centered_finite_derivate_radius_limits]: if D(nu, mu, a) = q along
    centred closed balls, then nu(B(a, r))/mu(B(a, r)) → q as r → 0+.
    Supporting lemma. *)
Theorem allard_centered_finite_derivate_radius_limits (R : realType)
    (X : metricType R) (mu nu : set X -> \bar R) (a : X) (q : R) :
  is_derivation_measure mu ->
  partial_function_graph
    (measure_derivate nu mu (@centered_closed_ball_relation R X)) a q%:E ->
  positive_radius_upper_limit
    (fun r => nu (metric_closed_ball a r)/mu (metric_closed_ball a r)) = q%:E /\
  positive_radius_lower_limit
    (fun r => nu (metric_closed_ball a r)/mu (metric_closed_ball a r)) = q%:E.
Proof.
move=> hMu hDerivate.
pose f := fun r => nu (metric_closed_ball a r)/mu (metric_closed_ball a r).
have hOutside := @centered_derivate_outside_null_ball_points R X mu nu a q%:E
  (derivation_measure_law hMu) hDerivate.
have hSmall (e : R) (hE : (0 < e)%R) :
    exists delta : R, (0 < delta)%R /\ forall r, (0 < r < delta)%R ->
      (q-e)%R%:E < f r /\ f r < (q+e)%R%:E.
  have [d [hD hAt]] := @covering_finite_limit_small_values R X
    (@centered_closed_ball_relation R X) (measure_ratio_function nu mu)
    a q e hDerivate hE.
  pose delta := (d/3)%R.
  have hDelta : (0 < delta)%R by rewrite /delta divr_gt0 // ltr0n.
  exists delta; split=> // r /andP[hR hSmallR].
  have hDiameter : extended_metric_diameter (metric_closed_ball a r) < d%:E.
    have hTwice : (r+r < d)%R by rewrite /delta in hSmallR; lra.
    have hStrict : (r+r)%R%:E < d%:E by rewrite lte_fin.
    apply: le_lt_trans _ hStrict.
    apply: (metric_diameter_least (extended_metric_diameter_specification _)).
    - rewrite lee_fin; exact: addr_ge0 (ltW hR) (ltW hR).
    - move=> x y hX hY; rewrite lee_fin.
      exact: metric_closed_ball_diameter_bound hX hY.
  have hRelation : centered_closed_ball_relation a (metric_closed_ball a r).
    by exists r.
  have hRatio := @centered_ball_ratio_positive_domain R X mu nu a r hMu
    hOutside hR.
  exact: hAt _ _ hRelation hDiameter hRatio.
have hUpper : positive_radius_upper_limit f <= q%:E.
  apply: (@extended_upper_bound_from_scaled_errors R
    (positive_radius_upper_limit f) q 1%R (@ler01 R)) => e hE.
  rewrite mul1r.
  have [d [hD hAt]] := hSmall e hE.
  apply: (@positive_radius_upper_eventual_bound R f (q+e)%R%:E d hD) => r hR.
  exact: ltW (hAt r hR).2.
have hLower : q%:E <= positive_radius_lower_limit f.
  apply: positive_radius_lower_approximate_bound => e hE.
  have [d [hD hAt]] := hSmall e hE.
  exists d; split=> // r hR; exact: ltW (hAt r hR).1.
have hOrder := positive_radius_limits_ordered f.
split; apply/eqP; rewrite eq_le; apply/andP; split.
- exact hUpper.
- exact: le_trans hLower hOrder.
- exact: le_trans hOrder hUpper.
- exact hLower.
Qed.

(** Source for [allard_relative_derivate_metric_density_one]: Federer 2.9.8,
    p. 156, and 4.1.28, p. 386; copy of Federer's
    [relative_derivate_metric_density_one]: if Θ^m(mu, a) = 1 and
    D(nu, mu, a) = q ≥ 0, then Θ^m(nu, a) = q. Supporting lemma. *)
Theorem allard_relative_derivate_metric_density_one (R : realType)
    (X : metricType R) m (mu nu : set X -> \bar R) (a : X) (q : R) :
  is_derivation_measure mu -> is_measure nu -> (0 <= q)%R ->
  partial_function_graph
    (measure_derivate nu mu (@centered_closed_ball_relation R X)) a q%:E ->
  partial_function_graph (metric_density m mu) a 1 ->
  partial_function_graph (metric_density m nu) a q%:E.
Proof.
move=> hMu hNu hQ hDerivate [hDensityUpper hDensityLower].
have hBase := derivation_measure_law hMu.
pose f := fun r => nu (metric_closed_ball a r)/mu (metric_closed_ball a r).
pose g := metric_ball_density m mu a.
have hF : forall r, (0 < r)%R -> 0 <= f r.
  move=> r hR; rewrite /f; apply: mule_ge0.
  - exact: measure_nonnegative hNu _.
  - rewrite inve_ge0; exact: measure_nonnegative hBase _.
have hG : forall r, (0 < r)%R -> 0 <= g r.
  move=> r hR; exact: metric_ball_density_nonnegative hBase hR.
have [hFU hFL] := allard_centered_finite_derivate_radius_limits hMu hDerivate.
have hProduct := allard_positive_radius_finite_unit_product hQ hF hG
  hFU hFL hDensityUpper hDensityLower.
have hOutside := @centered_derivate_outside_null_ball_points R X mu nu a q%:E
  hBase hDerivate.
have hEquality (r : R) (hR : (0 < r)%R) :
    f r*g r = metric_ball_density m nu a r.
  have hMassPositive :=
    @outside_null_ball_points_positive R X mu a r hBase hOutside hR.
  have hMassFinite : mu (metric_closed_ball a r) \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative hBase _)).
    exact: @derivation_measure_bounded_finite R X mu hMu _
      (@covering_closed_ball_bounded R X a r (ltW hR)).
  pose b := fine (mu (metric_closed_ball a r)).
  have hMassValue : mu (metric_closed_ball a r) = b%:E by rewrite /b fineK.
  have hB : (0 < b)%R by move: hMassPositive; rewrite hMassValue lte_fin.
  have hCancel : (b^-1)%R%:E*b%:E = 1.
    by rewrite -EFinM mulVf ?gt_eqF.
  rewrite /f /g /metric_ball_density hMassValue inver (gt_eqF hB).
  rewrite -muleA (muleA (b^-1)%R%:E b%:E _) hCancel mul1e.
  by [].
have hCongruence := @positive_radius_limits_eventual_congr R
  (fun r => f r*g r) (metric_ball_density m nu a) 1%R (@ltr01 R)
  (fun r hR => hEquality r (andP hR).1).
split.
- change (positive_radius_upper_limit (metric_ball_density m nu a) = q%:E).
  exact: eq_trans (esym hCongruence.1) hProduct.1.
- change (positive_radius_lower_limit (metric_ball_density m nu a) = q%:E).
  exact: eq_trans (esym hCongruence.2) hProduct.2.
Qed.

Local Open Scope ring_scope.

(** Source for [allard_carrier_metric_density_identification]: Federer
    2.10.19(4), p. 181, and 4.1.28, pp. 385–386; copy of Federer's
    [carrier_metric_density_identification]: if nu is a finite Borel regular
    measure, B is H^m measurable, nu = (H^m ⌞ B) ⌞ k with k ≥ 0 and
    Θ^m(nu, x) = k(x) for H^m almost all x ∈ B, then nu = H^m ⌞ Θ^m(nu, ·).
    Supporting lemma. *)
Theorem allard_carrier_metric_density_identification (R : realType)
    (X : metricType R) m (nu : set X -> \bar R) (B : set X) (k : X -> R) :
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
  apply: (measure_almost_everywhere_mono hMu _
    (measure_almost_everywhere_true hMu))
    => x _.
  exists (k x)%:E; split; first by rewrite real_total_integrand_graph.
  by rewrite lee_fin.
have hBNu : measure_measurable nu B.
  exact: (@measure_density_preserves_measurable_sets R X mu nu hMu
    (real_total_integrand k) B hDensity hPositive
    (measure_restrict_support_measurable hH B)).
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
  have hBound := @hausdorff_measure_le_spherical_measure R X m
    ((~` B) `\` Zero).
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
  have hSame : measure_almost_equal mu (real_total_integrand k)
      (real_total_integrand f).
    apply: (measure_almost_everywhere_mono hMu _ hCarried) => x hx.
    exists (k x)%:E; split; apply/real_total_integrand_graph;
      last by rewrite (hFOn x hx).
    reflexivity.
  have hNuF := measure_density_almost_equal hMu hDensity hSame.
  move=> A; exact: eq_trans (measure_density_unique hNuF hPsi A) (hRho A).
have hOnH : measure_almost_everywhere_on H B [set x |
    partial_function_graph (@metric_density R X m nu) x (k x)%:E].
  exact: hOn.
have hAlmost : measure_almost_equal H (real_total_integrand f)
    (@metric_density R X m nu).
  apply: (measure_almost_everywhere_mono hH _
    (measure_almost_everywhere_and hH
      ((measure_almost_everywhere_on_implication H B _).1 hOnH)
      ((measure_almost_everywhere_on_implication H (~` B) Zero).1 hOffH)))
    => x [hAt hZero].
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

Section EuclideanDensity.
Variable R : realType.
Variable n : nat.
Local Notation RnM := (inner_metric_space (@euclidean_inner_productP R n)).

(** Source for [allard_finite_absolute_continuous_density]: Federer 2.9.2,
    2.9.5–2.9.7, pp. 153–156: if lam and nu are finite Borel regular
    measures over R^n and nu is absolutely continuous with respect to lam,
    then nu = lam ⌞ g for a nonnegative real function g equal lam almost
    everywhere to the derivate D(nu, lam, ·) along centred closed balls. The
    proof follows Federer's [finite_euclidean_absolute_continuous_density],
    with the derivation context of the inner metric space of R^n
    ([finite_euclidean_centered_derivation_context]). Supporting lemma. *)
Lemma allard_finite_absolute_continuous_density (lam nu : set RnM -> \bar R) :
  is_measure lam -> is_borel_regular_measure lam -> (lam setT < +oo)%E ->
  is_measure nu -> is_borel_regular_measure nu -> (nu setT < +oo)%E ->
  is_absolutely_continuous_measure nu lam ->
  exists g : RnM -> R, (forall x, (0 <= g x)%R) /\
    is_measure_density lam (real_total_integrand g) nu /\
    measure_almost_everywhere lam [set x | partial_function_graph
      (measure_derivate nu lam (@centered_closed_ball_relation R RnM))
      x (g x)%:E].
Proof.
move=> hMu hMuBorel hMuFinite hNu hNuBorel hNuFinite hAbsolute.
pose V := @centered_closed_ball_relation R RnM.
have hContext := @finite_euclidean_centered_derivation_context R n lam
  hMu hMuBorel hMuFinite.
have hNuDerivation : is_derivation_measure nu.
  constructor; first exact: hNu.
  - exact: hNuBorel.
  - by move=> A _; exact: le_lt_trans (measure_mono hNu (subsetT A)) hNuFinite.
have [_ [_ hPartIff]] := @measure_continuous_part_decomposition R RnM lam nu
  (derivation_context_measure hContext) hNuDerivation.
have hPart : nu = measure_continuous_part nu lam := hPartIff.2 hAbsolute.
pose D := measure_derivate nu lam V.
have hMeas := @federer_2_9_6 R RnM lam nu V hContext hNuDerivation.
have hFinite := @federer_2_9_5 R RnM lam nu V hContext hNuDerivation.
have hPositive : measure_almost_everywhere lam
    (partial_extended_nonnegative_locus D).
  apply: (measure_almost_everywhere_mono hMu _ hFinite)=> x [z [hZ [hZ0 _]]].
  by exists z.
pose rho := measure_with_density lam D.
have hRhoDensity : is_measure_density lam D rho :=
  measure_with_density_laws lam D.
have hRho : is_measure rho :=
  measure_density_is_measure hMu hRhoDensity hPositive.
have hRhoBorel : is_borel_regular_measure rho.
  exact: (@density_is_borel_regular R RnM lam rho D
    (derivation_context_measure hContext) hRhoDensity hMeas hPositive).
have hEqual : nu = rho.
  apply: (borel_regular_measures_agree hNu hRho hNuBorel hRhoBorel)=> A hA.
  rewrite hPart.
  exact: (@derivation_continuous_part_density R RnM lam nu V A hContext
    hNuDerivation (@borel_regular_borel_measurable R RnM lam hMu
      hMuBorel A hA)).
have hDensity : is_measure_density lam D nu by rewrite hEqual.
pose u := @PartialFunctionExtension.value RnM (extended_real_line R) D 0%E.
pose g := fun x : RnM => Order.max 0%R (fine (u x)).
have hg x : (0 <= g x)%R by rewrite /g le_max lexx.
have hAgreement : measure_almost_equal lam D (real_total_integrand g).
  apply: (measure_almost_everywhere_mono hMu _ hFinite)
    => x [z [hZ [hZ0 hZFinite]]].
  have hZNumber : z \is a fin_num by rewrite (ge0_fin_numE hZ0).
  have hU : u x = z :=
    @PartialFunctionExtension.laws RnM (extended_real_line R) D 0%E x z hZ.
  have hFine0 : (0 <= fine z)%R by move: hZ0; rewrite -(fineK hZNumber) lee_fin.
  exists z; split; first exact: hZ.
  apply/real_total_integrand_graph.
  by rewrite /g hU (max_r hFine0) (fineK hZNumber).
have hgDensity := measure_density_almost_equal hMu hDensity hAgreement.
have hDerivate : measure_almost_everywhere lam
    [set x | partial_function_graph D x (g x)%:E].
  apply: (measure_almost_everywhere_mono hMu _ hAgreement)=> x [z [hZ hKZ]].
  move/real_total_integrand_graph: hKZ=> hValue.
  by subst z.
by exists g.
Qed.
End EuclideanDensity.
