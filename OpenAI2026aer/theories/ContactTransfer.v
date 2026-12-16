(** OpenAI (2026), Lemma 4.1. Return to the ambient
    convolution after solving the comparison problem on
    compact sets of representatives. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Transfer.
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

(** Source for [aer_contact_average]: blueprint ct:new-smoothing.
    The integral of the translated kernel against one
    positive measure. *)
Definition aer_contact_average (k : X * line -> line)
    (mu : measure) (y : X * line) :=
  @radon_value R V mu (fun z => k (y.1-z,y.2)).
Local Notation F := aer_contact_average.

(** Source for [aer_contact_excess]: blueprint ct:contact.
    The two terms of the signed source and the positive
    measure on the spatial projection. *)
Definition aer_contact_excess (k : X * line -> line)
    (mu nu h : measure) (y : X * line) :=
  F k mu y - F k nu y - F k h y.

Variable k : X * line -> line.
Hypothesis ck : continuous k.
Hypothesis per : @aer_contact_periodic_kernel R n d k.

(** Source for [aer_contact_represent_periodic]: blueprint ct:new-continuation.
    One can translate a space-time point in the domain to
    E without changing the value of any translated kernel. *)
Lemma aer_contact_represent_periodic :
    @aer_contact_periodic_domain R n d D -> @aer_contact_cover R n d E ->
    @aer_contact_representatives R n D E k.
Proof.
move=> pd cover x s dx.
have [z ez] := cover x.
exists (x-v z); split; first exact ez.
split.
- have h := pd x s [ffun i => -z i] dx.
  by rewrite aer_contact_lattice_negate in h.
- by move=> y t; rewrite addrAC -aer_contact_lattice_negate per.
Qed.

Variable p : X -> Z.
Hypothesis bp : is_borel_function p.
Hypothesis rep : forall x, exists z, val (p x) = x-v z.
Hypothesis ce : compact E.
Let cz := @compact_metric_subset_whole R V E ce.
Let cj := @metric_subset_inclusion_continuous R V E.
Let cp := @aer_contact_point_continuous R V D E.

Local Lemma pull (x : X) (s : R) :
    (fun z => k (x-j (p z),s)) = (fun z => k (x-z,s)).
Proof.
apply: funext=> y; have [z hz] := rep y.
by rewrite /j hz opprB addrA addrAC per.
Qed.

(** Source for [aer_contact_average_integral]: blueprint ct:new-smoothing.
    The integral exists even if the measure has unbounded
    support. The test factors through the compact set E. *)
Theorem aer_contact_average_integral (mu : measure) (x : X) (s : R) :
    @aer_contact_finite_measure R V mu ->
    is_measure_integral mu (real_total_integrand (fun z => k (x-z,s)))
      (F k mu (x,s))%:E.
Proof.
move=> fm.
have cf := @aer_contact_translate R n Z j cj k x s ck.
have h := @aer_contact_pull_test R V Z p cz bp mu fm _ cf.
rewrite /aer_contact_pull (pull x s) in h.
exact h.
Qed.

Variables mu nu : measure.
Variable m : R.
Let A := @aer_contact_signed R V Z p mu nu.
Local Notation B := (@aer_contact_residual R K Z l A m).
Variable rho : set K -> \bar R.
Let h := @aer_contact_image_measure R K V pi m rho.

(** Source for [aer_contact_transfer]: blueprint ct:new-projection.
    Evaluate the compact residual by the three ambient
    convolutions. *)
Theorem aer_contact_transfer :
    compact (@setT K) -> 0 < m -> prob rho -> forall x s,
    H (B rho) k (x,s) = aer_contact_excess k mu nu h (x,s).
Proof.
move=> cK mp pr x s.
have cf : continuous (fun z : X => k (x-z,s)).
  exact (@aer_contact_translate R n X id (fun z => @cvg_id X (nbhs z)) k x s ck).
have im := @aer_contact_projection_test R K V cK pi cp m mp rho _ pr cf.
have eq : (fun y => k (x-j (l y),s)) = (fun y => k (x-pi y,s)).
  by apply: funext=> y; rewrite /j /l aer_contact_space_val.
change (A (fun z => k (x-j z,s)) -
  m * radon_value rho (fun y => k (x-j (l y),s)) =
  F k mu (x,s) - F k nu (x,s) - F k h (x,s)).
rewrite eq /A /aer_contact_signed /aer_contact_pull (pull x s).
exact (congr1 (fun t => F k mu (x,s) - F k nu (x,s) - t) (esym (radon_valueP im))).
Qed.

(** Source for [aer_contact_excess_eq]: blueprint ct:contact.
    The values at a given scale are independent of any
    extension to smaller scales. *)
Lemma aer_contact_excess_eq (k' : X * line -> line) x s :
    (forall z, k (z,s) = k' (z,s)) -> forall h : measure,
      aer_contact_excess k mu nu h (x,s) =
      aer_contact_excess k' mu nu h (x,s).
Proof.
move=> same u.
have eq : (fun z => k (x-z,s)) = (fun z => k' (x-z,s)).
  by apply: funext=> z; exact: same.
by rewrite /aer_contact_excess /F /= eq.
Qed.
End Transfer.

(** Source for [aer_contact_interval_congr]: blueprint eq:ct:contact-signs.
    The integral only uses values between the two scales. *)
Lemma aer_contact_interval_congr (R : realType) (f g : R -> R)
    (s v w : R) :
    (forall t, s <= t <= v -> f t = g t) ->
    is_measure_subset_integral (@lebesgue_scalar_measure R) `[s,v]
      (real_total_integrand f) w%:E ->
    is_measure_subset_integral (@lebesgue_scalar_measure R) `[s,v]
      (real_total_integrand g) w%:E.
Proof.
move=> eq h.
apply: (@measure_integral_graph_equivalent R _ _ _ _ _ _ h)=> x y.
rewrite !partial_function_zero_extension_graph !real_total_integrand_graph.
case: (pselect (`[s,v] x))=> [hx|out].
- by rewrite /= in_itv /= in hx; rewrite (eq x hx).
- by split; move=> [[hx _]|h0]; [exfalso; exact (out hx)|right
    |exfalso; exact (out hx)|right].
Qed.
