(** OpenAI (2026), proof of Proposition 4.3.
    The sign information available at a contact centre. *)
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
  ContactSolution ContactCentres ContactGaussian ContactTransfer
  LocalisationConclusion.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Visits.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation Y := (metric_product V [the metricType R of line]).
Local Notation measure := (set X -> \bar R).
Local Notation F l := (@aer_contact_average R n (@aer_contact_gaussian R n l)).
Variable W : set Y.
Variable S : set X.
Variable m : R.

(** Source for [aer_contact_visits]: blueprint eq:ct:contact-signs
    and eq:ct:localized-cumulative. The predicate P records
    the inequalities at the scale above a centre. *)
Definition aer_contact_visits (P : measure -> X -> R -> Prop) :=
  exists h : measure, @aer_contact_finite_measure R V h /\
    is_radon_measure h /\ h setT = m%:E /\ measure_support h `<=` S /\
    forall x, measure_support h x -> exists s,
      @aer_contact_boundary R V W (x,s) /\ P h x s.

Variables a b : R.
Hypothesis dom : @aer_contact_domain R V a b W.
Hypothesis cs : compact S.

(** Source for [aer_contact_node_original]: blueprint eq:ct:contact-signs.
    Lemma 4.1 gives the comparison at every centre. *)
Theorem aer_contact_node_original (u : measure -> X * line -> line) :
    @aer_contact_result R n W S m u ->
    aer_contact_visits (fun h => @aer_contact_at R n W (u h)).
Proof.
move=> result.
have [h [fh [hr [mass [supp centres]]]]] :=
  @aer_contact_centres R n W S a b dom cs m u result.
exists h; split=> //; split=> //; split=> //; split=> // x hx.
have [s signs] := centres x hx.
exists s; split; first exact signs.1.
exact signs.
Qed.

Variables l r e : R.
Variable w : X -> line.
Variable L : X -> R -> R.
Variable nu : measure.

(** Source for [aer_contact_local_signs]: blueprint eq:ct:localized-cumulative.
    Keep the signed inequality at the contact and the
    cumulative inequality throughout the indicated interval. *)
Definition aer_contact_local_signs (h : measure) (x : X) (s : R) :=
  [ /\ 0 < w x, F l h (x,s) + (e/2)*F l nu (x,s) <= L x s &
    forall t, s <= t <= r -> exists z, 0 <= z /\
      is_measure_subset_integral (@lebesgue_scalar_measure R) `[s,t]
        (real_total_integrand (fun u => u * (L x u - (e/2)*F l nu (x,u))))
        z%:E ].

(** Source for [aer_contact_node_localisation]: blueprint
    eq:ct:localized-cumulative and eq:ct:contact-envelope.
    If the upper scale of the stopping region lies within
    the range of Lemma 4.2, every centre has a contact in
    that range. The full projected mass enters the charge. *)
Theorem aer_contact_node_localisation :
    b <= r -> @aer_localisation_result R n W S m l r e w L nu ->
    aer_contact_visits aer_contact_local_signs.
Proof.
move=> high [sigma [pr [sub [hm [hr [mass [supp signs]]]]]]].
pose h := measure_scale m (measure_pushforward (@fst X line) sigma).
exists h; split.
- constructor; first exact hm.
  + exact (@borel_regular_borel_measurable R V h hm (radon_borel_regular hm hr)).
  + by rewrite /h mass ltry.
split; first exact hr.
split; first exact mass.
split; first exact supp.
move=> x hx.
have [[z s] hs eq] :=
  @aer_contact_projection_support R n W S a b dom cs m sigma pr sub x hx.
change (z = x) in eq; subst z.
have bd := (sub (x,s) hs).1.
have sr := le_trans (andP (@aer_contact_boundary_range R V a b W dom x s bd)).2 high.
exists s; split; first exact bd.
exact (signs x s hs sr).
Qed.
End Visits.
