(** OpenAI (2026), Lemma 4.1. Pass from the compact
    comparison to the probability and its spatial image
    in the ambient space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval finmap cardinality normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground CompactMetricSubset TopologicalProductMaps
  CompactMaximum InnerNorm InnerMetric GrassmannAbbreviations EuclideanInnerProduct
  EuclideanCoordinateMetric FiniteCoordinates RealCurveDerivativeUP
  EuclideanCoordinateLineTopology InnerNormedTopology
  RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From Federer Require Import MeasureUP RadonMeasureUP MeasureSupport
  RealSegmentIntegralDifference SummableRealFunctionUP
  MeasureSubsetIntegral LebesgueScalarMeasure.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactAction ContactActionAlgebra
  ContactInterval ContactPrimitive ContactDerivative ContactPotential
  ContactHeat ContactConvolution ContactMaximum ContactDomain ContactCarrier
  ContactPenalty ContactSigns ContactProbability ContactSource.
From Federer Require Import MeasureIntegralUP MeasurePushforward
  MeasureScaleIntegral PartialFunctionUP PartialZeroExtension
  MeasureIntegralGraphEquivalence TopologicalBorel BorelFunctionUP.
From OpenAI2026aer Require Import ContactCell ContactBorel ContactComparison
  ContactBorelSource ContactProjection.
From Federer Require Import AffineGroupTopology EuclideanAdditiveGroup.
From OpenAI2026aer Require Import ContactTransfer ContactAmbient.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Solution.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation Y := (metric_product [the metricType R of X]
  [the metricType R of line]).
Local Notation V := [the metricType R of X].
Variable D : set Y.
Variable E : set X.
Variable d : R.
Local Notation v := (@aer_contact_lattice_vector R n d).
Local Notation Z := [the metricType R of (@metric_subset R V E)].
Local Notation entrance := (@aer_contact_entrance R V D E).
Local Notation K := [the metricType R of (metric_subset entrance)].
Local Notation prob := (@aer_contact_probability R K).
Let j (z : Z) := (val z : X).
Let l := @aer_contact_space R V D E.
Local Notation H := (@aer_contact_convolution R n Z j).

Local Notation measure := (set X -> \bar R).
Let pi (y : K) := (val y).1.
Local Notation W := [the metricType R of Y].
Let i (y : K) := (val y : Y).
Local Notation probability := (@aer_contact_probability R W).
Local Notation F := (@aer_contact_average R n).
Local Notation excess := (@aer_contact_excess R n).

(** Source for [aer_contact_result]: blueprint ct:contact.
    The mass and support conditions and the two inequalities.
    The positive measure h is the scaled spatial image of sigma. *)
Definition aer_contact_result (m : R) (u : measure -> X * line -> line) :=
  exists sigma, probability sigma /\ measure_support sigma `<=` entrance /\
    let h := measure_scale m (measure_pushforward (@fst X line) sigma) in
    is_measure h /\ is_radon_measure h /\ h setT = m%:E /\
    measure_support h `<=` E /\
    forall x s, measure_support sigma (x,s) ->
      0 <= u h (x,s) /\ forall t, s <= t -> exists w, 0 <= w /\
        is_measure_subset_integral (@lebesgue_scalar_measure R) `[s,t]
          (real_total_integrand (fun r => r * u h (x,r))) w%:E.

Variables a c : R.
Hypothesis dom : @aer_contact_domain R V a c D.
Hypothesis pd : @aer_contact_periodic_domain R n d D.
Hypothesis ce : compact E.
Hypothesis cover : @aer_contact_cover R n d E.
Variables mu nu : measure.
Hypothesis fm : @aer_contact_finite_measure R V mu.
Hypothesis fn : @aer_contact_finite_measure R V nu.
Let m := @aer_contact_signed_mass R V mu nu.
Hypothesis mp : 0 < m.

Let cx := @euclidean_locally_compact R n.
Let cy : locally_compact (@setT Y) :=
  @product_locally_compact X line cx (@aer_contact_real_locally_compact R).
Let cK := @aer_contact_carrier_compact R V a c D E dom ce.
Let ci := @metric_subset_inclusion_continuous R W entrance.
Let cp := @aer_contact_point_continuous R V D E.
Variable g : X * line -> line.

(** Source for [aer_contact_solution]: blueprint ct:contact.
    Only the values of g on the closed strip above the
    bottom scale enter either conclusion. *)
Theorem aer_contact_solution (k : X * line -> line)
    (p q : 'I_n -> X * line -> line) :
    @aer_contact_heat R n a k p q ->
    @aer_contact_periodic_kernel R n d k ->
    @aer_contact_oscillation R n k ->
    (forall x s, a <= s -> k (x,s) = g (x,s)) ->
    aer_contact_result m (excess g mu nu).
Proof.
move=> heat per flat eq.
have ck := @aer_contact_heat_continuous R n a k p q heat.
have [r [br rep]] := @aer_contact_borel_cover R n d E ce cover.
pose A := @aer_contact_signed R V Z r mu nu.
pose b := fine (mu setT) + fine (nu setT).
have cz := @compact_metric_subset_whole R V E ce.
have act := @aer_contact_signed_action R V Z r mu nu cz br fm fn.
have mass := @aer_contact_signed_one R V Z r mu nu fm fn.
have reps := @aer_contact_represent_periodic R n D E d k per pd cover.
have [rho [pr good]] := @aer_contact_inequalities R n D E k a c p q dom ce
  reps heat flat A b m act mp mass.
pose sigma := measure_pushforward i rho.
pose h := @aer_contact_image_measure R K V pi m rho.
have ps := @aer_contact_push_probability R K W cK i ci rho pr cy.
have supp := @aer_contact_push_support R K W cK i ci rho pr.
have [hm [hr total]] := @aer_contact_projection R K V cK cx pi cp m mp rho pr.
have proj := @aer_contact_scaled_support R K V cK pi cp rho pr m.
exists sigma; split; first exact ps.
split.
- move=> y sy; have [w _ <-] := supp y sy; exact (set_valP w).
split; first exact hm.
split; first exact hr.
split; first exact total.
split.
- move=> x hx; have [w _ <-] := proj x hx.
  exact (proj1 (proj2 (set_valP w))).
pose B := @aer_contact_residual R K Z l A m rho.
have ev (x : X) (s : R) : a <= s ->
    H B k (x,s) = excess g mu nu h (x,s).
  move=> lo.
  have e1 := @aer_contact_transfer R n D E d k ck per r rep
    mu nu m rho cK mp pr x s.
  have e2 := @aer_contact_excess_eq R n k mu nu g x s (fun z => eq z s lo) h.
  exact (eq_trans e1 e2).
move=> x s sy.
have [y hy ey] := supp (x,s) sy.
have lo := (andP (@aer_contact_time_bounds R V a c D E dom y)).1.
have signs := good y hy.
change (val y = (x,s)) in ey.
rewrite ey in signs lo.
have [initial intervals] := signs.
split.
- have xi : 0 <= H B k (x,s) := initial.
  rewrite (@ev x s lo) in xi; exact xi.
- move=> t st; have [w [wp iw]] := intervals t st.
  exists w; split; first exact wp.
  apply: (@aer_contact_interval_congr R _ _ s t w _ iw)=> v /andP[sv _].
  exact (congr1 (fun z => v*z) (@ev x v (le_trans lo sv))).
Qed.
End Solution.
