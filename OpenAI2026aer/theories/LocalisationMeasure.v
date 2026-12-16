(** OpenAI (2026), Lemma 4.2. The contact
    measure of a signed source on representatives. *)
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
From OpenAI2026aer Require Import ContactTransfer ContactAmbient ContactSolution ContactGaussian
  ContactHeatKernel ContactRadon.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section LocalisationMeasure.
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
Local Notation G := (@aer_contact_gaussian R n d).

Variables a c : R.
Hypothesis dp : 0 < d.
Hypothesis dom : @aer_contact_domain R V a c D.
Hypothesis pd : @aer_contact_periodic_domain R n d D.
Hypothesis ce : compact E.
Hypothesis cover : @aer_contact_cover R n d E.
Let cx := @euclidean_locally_compact R n.
Let cy : locally_compact (@setT Y) :=
  @product_locally_compact X line cx (@aer_contact_real_locally_compact R).
Let cK := @aer_contact_carrier_compact R V a c D E dom ce.
Let ci := @metric_subset_inclusion_continuous R W entrance.
Let cp := @aer_contact_point_continuous R V D E.

Variables (A : (Z -> R) -> R) (b m : R).
Hypotheses (act : @aer_contact_action R Z setT A b)
  (mp : 0 < m) (mass : A (fun _ => 1) = m).

(** Source for [aer_localisation_measure]: blueprint ct:contact,
    eq:ct:contact-signs and ct:localization. The functional A
    includes both negative margins. Its values on the translates
    of the Gaussian are prescribed by f. *)
Theorem aer_localisation_measure (f : X * line -> line) :
  (forall x s, 0 < s -> A (fun z => G (x-j z,s)) = f (x,s)) ->
  @aer_contact_result R n D E m (fun h y => f y - F G h y).
Proof.
move=> valf.
have ap := aer_contact_bottom_pos dom.
have [k [p [q [heat [per [flat eq]]]]]] := @aer_contact_periodised_heat R n a d ap dp.
have ck := @aer_contact_heat_continuous R n a k p q heat.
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
have ev (x : X) (s : R) : a <= s -> H B k (x,s) = f (x,s) - F G h (x,s).
  move=> lo.
  have cg : continuous (fun z : X => G (x-z,s)).
    have test := @aer_contact_translate R n X id
      (fun z => @cvg_id X (nbhs z)) k x s ck.
    have e : (fun z => G (x-z,s)) = (fun z => k (x-z,s)).
      by apply: funext=> z; rewrite /G (eq _ s lo).
    by rewrite e.
  have im := @aer_contact_projection_test R K V cK pi cp m mp rho _ pr cg.
  have base : (fun z => k (x-j z,s)) = (fun z => G (x-j z,s)).
    by apply: funext=> z; rewrite /G (eq _ s lo).
  have pos : (fun y => G (x-j (l y),s)) = (fun y => G (x-pi y,s)).
    by apply: funext=> y; rewrite /j /l aer_contact_space_val.
  change (B (fun z => k (x-j z,s)) = f (x,s) - F G h (x,s)).
  rewrite base /B /aer_contact_residual (valf x s (lt_le_trans ap lo)) pos.
  exact (congr1 (fun t => f (x,s) - t) (esym (radon_valueP im))).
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
move=> t st; have [w [wp iw]] := intervals t st.
exists w; split; first exact wp.
apply: (@aer_contact_interval_congr R _ _ s t w _ iw)=> v /andP[sv _].
exact (congr1 (fun z => v*z) (@ev x v (le_trans lo sv))).
Qed.
End LocalisationMeasure.
