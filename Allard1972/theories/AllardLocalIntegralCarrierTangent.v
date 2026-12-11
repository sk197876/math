(** Allard (1972), 3.5(1)(b), p. 432, for a local integral varifold.
    A measurable portion of its positive-density carrier has the same
    approximate tangent plane as its weight, almost everywhere.
    Exhaust the open set by compact cuts and use locality. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal topology.
From Federer Require Import EuclideanInnerProduct InnerMetric InnerNorm HilbertFormCompactness
  NormMetric PositiveRadiusEventualCongruence MetricClosedBalls EuclideanDistributionMeasureContext
  RestrictedApproximateTangent MetricDensityZero MetricDensityZeroUnions
  MetricSubsetBackground MetricDensities HausdorffMeasure HausdorffClosedCoverAgreement
  MeasureUP MeasureBasic MeasureRestriction MeasureFiniteClosure
  MeasureAlmostUP MeasureAlmostBasic RadonMeasureUP BorelRegularMeasureUP
  TopologicalBorel BorelFamilyBasic PartialFunctionUP MeasureApproximateTangentUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction
  AllardLocalIntegralCut AllardLocalWeightRegularity AllardIntegralCarrierTangent
  AllardLocalIntegralDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocalIntegralCarrierTangent.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation XN := (real_norm_metric_space (inner_norm_real_norm IP)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pt := (@grassmann_bundle_point R n k).
Local Notation H := (@hausdorff_measure R X k).
Local Notation tangent := (@approximate_tangent_plane R n k).
Variable U : set X.
Variable V : set (@metric_subset R GB (pt @^-1` U)) -> \bar R.
Local Notation mu := (local_varifold_weight V).

(** Source for [opens_norm]: the metric and norm topologies on the
    Euclidean space coincide, used here to localise Allard 3.5(1)(b). *)
Local Lemma opens_norm (O : set X) : open O -> @open XN O.
Proof.
exact: (continuousP (fun x : XN => (x : X))).1
  (@euclidean_distribution_norm_to_inner R n) O.
Qed.

(** Source for [tangent_open_local]: Federer 3.2.19, p. 256,
    applied to an open restriction. The omitted set has zero
    density at each point of the open part. *)
Local Lemma tangent_open_local (phi : set X -> \bar R) (O : set X) (x : X) :
  is_measure phi -> @open XN O -> O x ->
  measure_approximate_tangent_cone (inner_norm_real_norm IP) (measure_restrict phi O) k x =
  measure_approximate_tangent_cone (inner_norm_real_norm IP) phi k x.
Proof.
move=> measure_phi open_O Ox.
have near : nbhs (x : XN) O by move: open_O; rewrite openE=> h; exact: h x Ox.
have [d d0 in_O] := (metricType_numDomainType.nbhs_mdistP (x : XN) O).1 near.
have local_omitted : exists e : R, 0 < e /\
    forall y : XN, mdist x y < e -> (setT `\` O) y -> set0 y.
  by exists d; split=> // y yd [_ not_O]; exfalso; exact: not_O (in_O y yd).
have null := @metric_restricted_density_zero_local_mono R XN k phi (setT `\` O)
  set0 x measure_phi local_omitted (@metric_restricted_density_zero_empty R XN k phi x measure_phi).
have h := @restricted_approximate_tangent_equal R _ _ (inner_norm_real_norm IP)
  k phi O setT x measure_phi (subsetT O) null.
have whole : @measure_restrict R XN phi setT = phi.
  by apply: funext=> S; rewrite /measure_restrict setTI.
by move: h; rewrite whole.
Qed.

(** Source for [cut_tangent_agreement]: Allard 3.5(1)(b), p. 432,
    applied to the integral varifold cut on a compact subset of U. *)
Local Lemma cut_tangent_agreement (K O B : set X) :
  open U -> is_local_integral_varifold V -> compact K -> K `<=` U ->
  open O -> O `<=` K -> measure_measurable H B -> B `<=` O ->
  (forall x, B x -> (0 < upper_metric_density k mu x)%E) ->
  measure_almost_everywhere_on H B
    (partial_function_agreement (tangent mu) (tangent (measure_restrict H B))).
Proof.
move=> open_U integral_V compact_K K_U open_O O_K measurable_B B_O positive_B.
pose W := allard_local_base_cut V K.
pose tau := varifold_weight W.
have integral_W := allard_local_integral_cut open_U compact_K K_U integral_V.
have [measure_tau radon_tau] := allard_3_1 integral_W.1.
have bound_K : (tau K < +oo)%E by exact: (@radon_compact_finite R X tau radon_tau K compact_K).
have finite_W : (tau setT < +oo)%E.
  rewrite /tau /W !allard_local_base_cut_weight setTI.
  move: bound_K; by rewrite /tau /W allard_local_base_cut_weight setIid.
have weight_agrees S : S `<=` K -> tau S = mu S.
  by move=> S_K; rewrite /tau /W allard_local_base_cut_weight (setIidl S_K).
have same_restricted : @measure_restrict R XN tau O = @measure_restrict R XN mu O.
  apply: funext=> S; rewrite /measure_restrict.
  by apply: weight_agrees=> x [Ox _]; exact: O_K x Ox.
have open_ON := opens_norm open_O.
have positive_tau x : B x -> (0 < upper_metric_density k tau x)%E.
  move=> Bx; have Ox := B_O x Bx.
  have near_O : nbhs x O by move: open_O; rewrite openE=> h; exact: h x Ox.
  have [d d0 in_O] := (metricType_numDomainType.nbhs_mdistP x O).1 near_O.
  have equal_ball r : 0 < r < d -> metric_ball_density k tau x r = metric_ball_density k mu x r.
    move=> /andP [_ rd].
    have ball_K : metric_closed_ball x r `<=` K.
      by move=> y hy; exact: O_K y (in_O y (le_lt_trans hy rd)).
    by rewrite /metric_ball_density (weight_agrees _ ball_K).
  have le_ball r : 0 < r < d -> (metric_ball_density k tau x r <= metric_ball_density k mu x r)%E.
    by move=> hr; rewrite (@equal_ball r hr).
  have ge_ball r : 0 < r < d -> (metric_ball_density k mu x r <= metric_ball_density k tau x r)%E.
    by move=> hr; rewrite (@equal_ball r hr).
  have [_ le_upper] := positive_radius_limits_eventual_comparison d0 le_ball.
  have [_ ge_upper] := positive_radius_limits_eventual_comparison d0 ge_ball.
  have same : upper_metric_density k tau x = upper_metric_density k mu x.
    by apply/eqP; rewrite eq_le le_upper ge_upper.
  by rewrite same; exact: positive_B x Bx.
have domination S : (H (B `&` S) <= tau S)%E.
  apply: le_trans _ (@measure_mono R X tau measure_tau (B `&` S) S (@subIsetr X B S)).
  apply: (@allard_integral_hausdorff_weight_bound R n k W (B `&` S) integral_W finite_W).
  by move=> x [Bx _]; exact: positive_tau x Bx.
have finite_HB : (H B < +oo)%E.
  have h := domination setT.
  by rewrite setIT in h; exact: le_lt_trans h finite_W.
have h := @allard_integral_carrier_tangent R n k W B integral_W measurable_B finite_HB domination.
apply: (measure_null_subset (@hausdorff_measure_is_measure R X k) _ h)=> x [Bx failure].
split=> //; move=> [S [graph_tau graph_B]]; apply: failure; exists S; split=> //.
have Ox := B_O x Bx.
have local_tau := @tangent_open_local tau O x measure_tau open_ON Ox.
have measure_mu := local_varifold_weight_is_measure integral_V.1.
have local_mu := @tangent_open_local mu O x measure_mu open_ON Ox.
apply/approximate_tangent_planeE.
rewrite -local_mu -same_restricted local_tau.
exact: (approximate_tangent_planeE _ _ _).1 graph_tau.
Qed.

(** Source for [allard_local_integral_carrier_tangent]: Allard
    (1972), 3.5(1)(b), p. 432. Supporting local comparison with
    a measurable portion of the positive-density carrier. *)
Theorem allard_local_integral_carrier_tangent (B : set X) :
  open U -> is_local_integral_varifold V -> measure_measurable H B -> B `<=` U ->
  (forall x, B x -> (0 < upper_metric_density k mu x)%E) ->
  measure_almost_everywhere_on H B
    (partial_function_agreement (tangent mu) (tangent (measure_restrict H B))).
Proof.
move=> open_U integral_V measurable_B B_U positive_B.
have [K [O [K_laws O_laws _ cover]]] := @open_set_compact_exhaustion R n U open_U.
pose J i := B `&` O i.
pose exceptional i := J i `\` partial_function_agreement
  (tangent mu) (tangent (measure_restrict H (J i))).
have measure_H := @hausdorff_measure_is_measure R X k.
have null_i i : H (exceptional i) = 0%E.
  have measurable_O := @borel_regular_borel_measurable R X H measure_H
    (@hausdorff_measure_borel_regular R X k) (O i) (open_borel_set (O_laws i).1).
  have measurable_J := measure_measurable_intersection measure_H measurable_B measurable_O.
  exact: (@cut_tangent_agreement (K i) (O i) (J i) open_U integral_V
    (K_laws i).1 (K_laws i).2 (O_laws i).1 (O_laws i).2
    measurable_J (@subIsetr X B (O i)) (fun x hx => positive_B x hx.1)).
have null_all := measure_null_countable_union measure_H (countableP [set: nat]) (fun i _ => null_i i).
apply: (measure_null_subset measure_H _ null_all)=> x [Bx failure].
have [i _ Ox] := cover x (B_U x Bx).
exists i=> //; split; first exact: conj Bx Ox.
move=> [S [graph_mu graph_J]]; apply: failure; exists S; split=> //.
have local_J := @tangent_open_local (measure_restrict H B) (O i) x
  (measure_restrict_is_measure measure_H B) (opens_norm (O_laws i).1) Ox.
rewrite @measure_restrict_intersection in local_J.
apply/approximate_tangent_planeE; rewrite -local_J.
exact: (approximate_tangent_planeE _ _ _).1 graph_J.
Qed.

End LocalIntegralCarrierTangent.
