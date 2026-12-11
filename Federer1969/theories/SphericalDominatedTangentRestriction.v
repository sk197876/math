(** Federer (1969), 4.1.28, p. 386,
    implication (4) to (5): compare
    the variation and Hausdorff tangents
    on finite multiplicity bands. This
    supporting restriction step reuses the
    omitted-set density theorem 2.10.19(4),
    p. 181, and the actual tangent
    restriction law of 3.2.19, p. 256. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureBasic
  MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  BorelRegularMeasureUP HausdorffMeasure SphericalMetricDensityTheorems
  PartialFunctionUP MetricDensities MeasureApproximateTangentUP
  RestrictedApproximateTangent.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [spherical_dominated_tangent_restriction]:
    the passage from a multiplicity band
    to the whole measure in 4.1.28,
    p. 386. The exceptional set is
    null for the original spherical measure;
    any dominated reference measure has
    the same null exception. This
    includes the restricted Hausdorff carrier. *)
Theorem spherical_dominated_tangent_restriction (R : realType)
    (X : lmodType R) (NX : X -> R) (hNX : is_real_norm NX) m
    (rho kappa : set X -> \bar R) (E : set X) :
  is_measure rho ->
  @is_borel_regular_measure R (real_norm_metric_space hNX) rho ->
  rho setT < +oo -> is_measure kappa ->
  (forall A, kappa A <= @spherical_measure R (real_norm_metric_space hNX) m A) ->
  measure_measurable rho E ->
  measure_almost_everywhere_on kappa E [set a |
    measure_approximate_tangent_cone hNX (measure_restrict rho E) m a =
    measure_approximate_tangent_cone hNX rho m a].
Proof.
move=> hRho hBorel hFinite hKappa hDomination hE.
pose M := real_norm_metric_space hNX.
pose S := @spherical_measure R M m.
pose Good := [set a | partial_function_graph
  (@metric_density R M m (measure_restrict rho (~` E))) a 0].
have hComplement := @measure_measurable_complement R X rho E hE.
have hComplementFinite : rho (~` E) < +oo.
  exact: (le_lt_trans (@measure_mono R X rho hRho (~` E) setT (subsetT _)) hFinite).
have hOff := @federer_2_10_19_4 R M m rho (~` E)
  hRho hBorel hComplement hComplementFinite.
rewrite setCK in hOff.
change (S (E `\` Good) = 0) in hOff.
have hKappaZero : kappa (E `\` Good) = 0.
  have hBound : kappa (E `\` Good) <= S (E `\` Good) := hDomination _.
  rewrite hOff in hBound.
  apply/eqP; by rewrite eq_le hBound (measure_nonnegative hKappa).
apply: (@measure_null_subset R X kappa hKappa _ _ _ hKappaZero)
  => a [hA hNotEqual]; split=> // hZero; apply: hNotEqual.
have hLoss : partial_function_graph
    (@metric_density R M m (measure_restrict rho (setT `\` E))) a 0.
  by rewrite setTD.
have hEquality := @restricted_approximate_tangent_equal R X NX hNX m rho E setT a
  hRho (subsetT E) hLoss.
have hWhole : measure_restrict rho setT = rho.
  apply: funext => A; by rewrite /measure_restrict setTI.
by rewrite hWhole in hEquality.
Qed.
