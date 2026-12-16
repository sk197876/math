(** OpenAI (2026), proof of Proposition 4.3.
    At every centre of the spatial measure there is a
    scale with both contact inequalities. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground TopologicalProductMaps InnerNorm InnerMetric
  InnerNormedTopology GrassmannAbbreviations EuclideanInnerProduct.
From OpenAI2026aer Require Import ContactCell ContactDomain.
From Federer Require Import CompactMetricSubset CompactMaximum
  MeasureUP RadonMeasureUP MeasureSupport RadonSupport
  MeasureAlmostBasic MeasureScaleIntegral MeasurePushforward
  MeasureSubsetIntegral LebesgueScalarMeasure SummableRealFunctionUP
  BorelRegularMeasureUP RadonBorelRegularity.
From OpenAI2026aer Require Import ContactProbability ContactBorelSource
  ContactSolution.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Centres.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation Y := (metric_product V [the metricType R of line]).
Local Notation W := [the metricType R of Y].
Local Notation measure := (set X -> \bar R).
Local Notation prob := (@aer_contact_probability R W).
Let pi := @fst X line.
Variable D : set Y.
Variable E : set X.
Local Notation entrance := (@aer_contact_entrance R V D E).

(** Source for [aer_contact_at]: blueprint eq:ct:contact-signs.
    These are the data at a point of the support of the
    contact probability. *)
Definition aer_contact_at (u : X * line -> line) (x : X) (s : R) :=
  @aer_contact_boundary R V D (x,s) /\
  0 <= u (x,s) /\ forall t, s <= t -> exists w, 0 <= w /\
    is_measure_subset_integral (@lebesgue_scalar_measure R) `[s,t]
      (real_total_integrand (fun r => r * u (x,r))) w%:E.

Variables a c : R.
Hypothesis dom : @aer_contact_domain R V a c D.
Hypothesis ce : compact E.
Variable m : R.

(** Source for [aer_contact_projection_support]: blueprint
    ct:new-projection. The image of the compact support of
    the probability is closed. Its complement has zero mass
    for the scaled image. *)
Lemma aer_contact_projection_support sigma :
    prob sigma -> measure_support sigma `<=` entrance ->
    measure_support (measure_scale m (measure_pushforward pi sigma)) `<=`
      pi @` measure_support sigma.
Proof.
move=> [hm [hr mass]] sub.
have cs : compact (measure_support sigma).
  exact (subclosed_compact (@measure_support_closed R W sigma)
    (@aer_contact_entrance_compact R V a c D dom E ce) sub).
have cp : continuous (pi : Y -> X) := @first_projection_continuous X line.
have ci := continuous_compact (continuous_subspaceT cp) cs.
have cl := compact_closed (@metric_hausdorff R V) ci.
move=> x hx; apply: contrapT=> out.
rewrite (@measure_support_formula R V _) in hx.
apply: hx; exists (~` (pi @` measure_support sigma)); last exact out.
split; first exact (closed_openC cl).
have null : sigma (pi @^-1` (~` (pi @` measure_support sigma))) = 0%E.
  apply: (@measure_null_subset R W sigma hm _ (~` measure_support sigma)
    _ (radon_support_complement_null hm hr)).
  by move=> y hy sy; apply: hy; exists y.
by rewrite /measure_scale /measure_pushforward null mule0.
Qed.

(** Source for [aer_contact_centres]: blueprint ct:contact,
    eq:ct:contact-envelope. Pass from a probability on the
    entrance boundary to the centres to which the covering
    theorems apply. No choice of a measurable scale occurs. *)
Theorem aer_contact_centres (u : measure -> X * line -> line) :
    @aer_contact_result R n D E m u ->
    exists h : measure, @aer_contact_finite_measure R V h /\
      is_radon_measure h /\ h setT = m%:E /\ measure_support h `<=` E /\
      forall x, measure_support h x -> exists s, aer_contact_at (u h) x s.
Proof.
move=> [sigma [pr [sub [hm [hr [mass [supp signs]]]]]]].
pose h := measure_scale m (measure_pushforward pi sigma).
exists h; split.
- constructor; first exact hm.
  + exact (@borel_regular_borel_measurable R V h hm (radon_borel_regular hm hr)).
  + by rewrite /h /pi mass ltry.
split; first exact hr.
split; first exact mass.
split; first exact supp.
move=> x hx.
have [[z s] hs eq] := @aer_contact_projection_support sigma pr sub x hx.
change (z = x) in eq; subst z.
exists s; split; first exact (sub (x,s) hs).1.
exact (signs x s hs).
Qed.
End Centres.
