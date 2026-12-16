(** Kolasiński, Lemma 10.7. Restrict the weight and the
    Hausdorff measure of the integral-density carrier to
    the same closed ball. The graph over the nearest
    point's projection controls the resulting height integral. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm Hom
  MetricClosedBalls HausdorffMeasure HausdorffClosedCoverAgreement TopologicalBorel
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction MeasureRestrictionSupport MeasureAlmostUP MeasureAlmostBasic
  BorelRegularMeasureUP BorelRegularRestriction MeasurableFunctionUP MeasureIntegralUP MeasureSubsetIntegral
  RestrictedIntegralIdentity SummableRealFunctionUP.
From Allard Require Import AllardGrassmann.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements NearestPointContinuity.
From MK2 Require Import Section8LemmaSetting DecayApproximateHeight DecayApproximateHeightIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayApproximateHeightOnCarrier.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Variables (T : projection_grassmann R n m) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (mu : set (X n) -> \bar R) (A M : set (X n)) (v : X m -> X l) (d : X n -> R) (s L w : R).
Local Notation H := (@hausdorff_measure R (X n) m).
Local Notation B := (@metric_closed_ball R (X n) 0 s).
Local Notation D x := (N m x < 3*s/2).
Local Notation height z := (N l (q z-v (p z))).
Local Notation square u := (real_total_integrand (fun z => (u z)^+2)).
Local Notation nu := (measure_restrict H (A `&` B)).
Local Notation rho := (measure_restrict mu B).

Theorem mk2_10_7_vertical_height_on_carrier :
  is_measure mu -> is_borel_regular_measure mu -> (mu B < +oo)%E ->
  measure_measurable H A -> (forall E, (H (A `&` E) <= mu E)%E) ->
  0 < s -> 0 <= L -> mk2_8_2_projections T p q ->
  (forall x y, D x -> D y -> N l (v x-v y) <= L*N m (x-y)) ->
  (forall y, M y -> D (p y) -> q y = v (p y)) ->
  (forall z, B z -> federer1959_unp M z /\ D (p (federer1959_nearest_point M z)) /\
    federer1959_distance M z = (d z)%:E) ->
  is_measure_measurable_function nu (square (fun z : X n => height z)) ->
  is_measure_subset_integral mu B (square d) w%:E ->
  exists t : R, is_measure_subset_integral H (A `&` B) (square (fun z : X n => height z)) t%:E /\
    0 <= t <= (1+L)^+2*w.
Proof.
move=> measure_mu regular_mu finite_B measured_A dominated s0 L0 frame lipschitz graph nearest measured_height distance_integral.
have measure_H := @hausdorff_measure_is_measure R (X n) m.
have B_borel := closed_borel_set (@metric_closed_ball_closed R (X n) 0 s).
have reg_H := @hausdorff_measure_borel_regular R (X n) m.
have measured_mu_B := @borel_regular_borel_measurable R (X n) mu measure_mu regular_mu B B_borel.
have measured_H_B := @borel_regular_borel_measurable R (X n) H measure_H reg_H B B_borel.
have measured_cut := measure_measurable_intersection measure_H measured_A measured_H_B.
have measure_rho := measure_restrict_is_measure measure_mu B.
have measure_nu := measure_restrict_is_measure measure_H (A `&` B).
have regular_rho := @borel_regular_restrict_borel R (X n) mu measure_mu regular_mu B B_borel.
have finite_rho : (rho setT < +oo)%E by rewrite /measure_restrict setIT.
have borel_nu S : borel_set S -> measure_measurable nu S.
  move=> S_borel; apply: measure_restrict_measurable.
  exact: (@borel_regular_borel_measurable R (X n) H measure_H reg_H S S_borel).
have domination S : (nu S <= rho S)%E.
  rewrite /measure_restrict -setIA; exact: dominated.
have I := (@restricted_integral_zero_extension_iff R (X n) mu measure_mu B _ _ measured_mu_B).2 distance_integral.
have height_compare : measure_almost_everywhere rho [set z : X n | 0 <= height z /\ height z <= (1+L)*d z].
  have on_B := @measure_restrict_outside_null R (X n) mu measure_mu B (~` B) (fun _ hz => hz).
  apply: (@measure_almost_everywhere_mono R (X n) rho measure_rho _ _ _ on_B)=> z Bz.
  have [unp [foot equals]] := nearest z Bz.
  have point := @mk2_10_7_vertical_height_from_graph_distance R m l T p q M v s L s0 L0 frame lipschitz graph z Bz unp foot.
  rewrite equals -EFinM lee_fin in point.
  by split; first exact: inner_norm_nonnegative.
have [t [integral bounds]] := @mk2_10_7_vertical_height_integral R (X n) rho nu (fun z => height z) d L w
  measure_rho measure_nu regular_rho finite_rho borel_nu domination L0 measured_height I height_compare.
exists t; split=> //.
exact: ((@restricted_integral_zero_extension_iff R (X n) H measure_H (A `&` B) _ _ measured_cut).1 integral).
Qed.

End DecayApproximateHeightOnCarrier.
