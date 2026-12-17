(** Federer (1969), 4.3.5, pp. 442–443. The translated integrals
    of the flat-norm distance are measurable profiles of the joint
    centre. This is the Fubini step of 2.6.2(4), p. 117, on the
    translated sections of 3.1.3(4), p. 213. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions EuclideanBlockCoordinates EuclideanSliceTranslation
  EuclideanSliceMeasurability EuclideanAffineSubsetIntegral MetricClosedBalls
  RealMetricBackground ExtendedRealOrderTopology PartialFunctionUP
  PartialFunctionBasic PartialFunctionPair PartialFunctionPostcomposition
  PartialFunctionPrecomposition PartialZeroExtension PartialExtendedOrderLoci
  MeasureUP MeasureBasic MeasureSplit MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureSubsetIntegral MeasureNonnegativeIntegral
  MeasurableFunctionUP MeasurableGraphEquivalence MeasurableMetricDistance
  CountablyMeasurableProduct CountablyMeasurableFunctions CountablyMeasurableUP
  CountablyMeasurableNullModification MeasurableZeroExtension MeasurableRealEmbedding
  ZeroExtensionNonnegative ProductMeasure ProductFunctionMeasurability
  ProductRectangleMeasurability PartialProductSections NonnegativeProductFubini
  ParameterizedIntegral ParameterizedIntegralLaws SummableRealFunctionUP
  SliceIteratedScalarAverages.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [slice_iterated_ball_translation]: the translation
    of the integrating ball in M_sigma, Federer 4.3.5, p. 442, with
    the Euclidean distance of 1.7.1, p. 28. *)
Local Lemma slice_iterated_ball_translation (R : realType) d
    (y : R_n R d) (r : R) :
  let M := real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R d)) in
  let B := @metric_closed_ball R [the metricType R of M] in
  ((fun x : M => y + x) @` (B 0 r)) = B y r.
Proof.
move=> M B.
have hDist (x : M) : mdist (y : M) (y + x : M) = mdist (0 : M) x.
  by rewrite !real_norm_metric_distanceE opprD addrA subrr !add0r.
apply/seteqP; split.
  move=> x [w hw <-].
  by change (mdist (y : M) (y + w : M) <= r); rewrite hDist.
move=> x hx.
have he : y + (x - y) = x by rewrite addrC subrK.
exists (x - y); last exact: he.
by change (mdist (0 : M) (x - y : M) <= r); rewrite -hDist he.
Qed.

Section SliceIteratedMetricKernel.
Variable R : realType.
Variables k l : nat.
Local Notation E d := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation EN d := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R d))).
Local Notation Y := (E k).
Local Notation Z := (E l).
Local Notation A := (E (k + l)).
Local Notation mu := (@euclidean_lebesgue_measure R (k + l)).
Local Notation nu := (@euclidean_lebesgue_measure R k).
Local Notation hm := (euclidean_lebesgue_is_measure R (k + l)).
Local Notation hn := (euclidean_lebesgue_is_measure R k).
Local Notation prod := (product_measure hm hn).
Local Notation hp := (product_measure_is_measure hm hn).
Local Notation tr := (@euclidean_slice_translation R k l).
Local Notation join := (@euclidean_block_join R k l).
Local Notation B y r := (@metric_closed_ball R [the metricType R of EN k] y r).
Variable V : metricType R.
Variable F : A -> V.

(** Source for [slice_iterated_metric_difference]: the distance
    to the joint slice used in the second differentiation of Federer
    4.3.5, p. 443, written on the translated section of p. 442. *)
Definition slice_iterated_metric_difference (p : A * Y) : R :=
  mdist (F (tr p.1 p.2)) (F p.1).

Local Notation dif := (real_total_integrand slice_iterated_metric_difference).
Local Notation ker r := (partial_function_zero_extension (0 : extended_real_line R)
  ((@setT A) `*` B (0 : Y) r) dif).

(** Source for [slice_iterated_metric_profile]: the actual inner
    integral of the nonnegative translated ball kernel in Federer
    4.3.5, pp. 442–443, with the integral graph of 2.4.2, p. 81. *)
Definition slice_iterated_metric_profile r :=
  parameterized_integral nu (partial_product_vertical_section (ker r)).

(** Source for [slice_iterated_metric_profile_measurable]: the
    inner integral of the translated distance is measurable, by
    2.3.2(5), p. 73, 2.6.2(4), p. 117, and 3.1.3(4), p. 213, in
    the second mean of Federer 4.3.5, p. 443. *)
Lemma slice_iterated_metric_profile_measurable r (D : set V) :
  countable D -> dense D ->
  is_measure_measurable_function mu (partial_function_total F) ->
  is_measure_measurable_function mu (slice_iterated_metric_profile r).
Proof.
move=> hD hDense hF.
(* Federer 3.1.3(4), p. 213, translates each section by its centre. *)
have hTr := euclidean_translated_slices_measurable hF.
have hFirst := product_measurable_first_function hm hn hF.
have hDist := measurable_partial_metric_distance hp hD hDense hTr hFirst.
have hW : is_measure_measurable_function prod
    (partial_function_total (fun p => (slice_iterated_metric_difference p : real_line_metric R))).
  apply: (measurable_function_graph_equivalent _ hDist)=> p c.
  case: p=> x t.
  change ((exists p : V * V, ((F (tr x t) = p.1) /\ (F x = p.2)) /\
      mdist p.1 p.2 = c) <-> slice_iterated_metric_difference (x, t) = c).
  split.
    by move=> [[a b] [[<- <-] <-]].
  move=> <-; exists (F (tr x t), F x); split; first by split.
  by [].
have hW0 : is_measure_measurable_function prod dif.
  have hEmbed := measurable_total_real_embedding hp hW.
  apply: (measurable_function_graph_equivalent _ hEmbed)=> p a.
  by rewrite real_total_integrand_graph.
have hS : measure_measurable prod ((@setT A) `*` B (0 : Y) r).
  exact: (@product_measure_rectangle_measurable R [the choiceType of A] [the choiceType of Y]
    mu nu hm hn setT (B (0 : Y) r) (measure_measurable_whole hm)
    (@slice_iterated_ball_measurable R k 0 r)).
have hKm := measurable_zero_extension hp (0 : extended_real_line R) hS hW0.
have hPositive : measure_almost_everywhere prod (partial_extended_nonnegative_locus dif).
  apply: (measure_almost_everywhere_mono hp _ (measure_almost_everywhere_true hp))=> p _.
  exists (slice_iterated_metric_difference p)%:E; split.
    by rewrite real_total_integrand_graph.
  by rewrite lee_fin /slice_iterated_metric_difference; exact: mdist_ge0.
have hKp := zero_extension_nonnegative_almost hp ((@setT A) `*` B (0 : Y) r) hPositive.
have [hKi _] := nonnegative_measurable_function_integral hp hKm hKp.
have hAll : measure_countably_measurable prod setT := @product_whole_countably_measurable R
  [the choiceType of A] [the choiceType of Y] mu nu hm hn
  (euclidean_lebesgue_countably_measurable R (k + l))
  (euclidean_lebesgue_countably_measurable R k).
have hKc := countably_measurable_function_on_countable_source hp
  (@extended_real_zero_closed R) hAll hKm.
(* Federer 2.6.2(4), proof p. 117, on the actual inner integral. *)
exact: (@product_nonnegative_vertical_fubini R [the choiceType of A] [the choiceType of Y]
  mu nu hm hn (ker r) _ hKi hKc hKp).1.
Qed.

(** Source for [slice_iterated_metric_profile_value]: the translation
    from the centred ball to the integrating ball at the centre, as
    in Federer 4.3.5, p. 442, by 2.7.16, p. 135. *)
Lemma slice_iterated_metric_profile_value r (y : Y) (z : Z) a :
  is_measure_subset_integral nu (B y r)
    (real_total_integrand (fun t => mdist (F (join (t, z))) (F (join (y, z))))) a ->
  partial_function_graph (slice_iterated_metric_profile r) (join (y, z)) a.
Proof.
move=> hA.
pose w := real_total_integrand
  (fun t => mdist (F (join (t, z))) (F (join (y, z)))).
have hTrans := @euclidean_translation_subset_integral_iff R k
  y (B (0 : Y) r) w a.
rewrite slice_iterated_ball_translation in hTrans.
apply: (parameterized_integral_specification _ _ _ _).2.
apply: (measure_integral_graph_equivalent _ (hTrans.1 hA))=> t c.
change (partial_function_graph (partial_function_zero_extension
    (0 : extended_real_line R) (B (0 : Y) r)
    (partial_function_precompose (fun s : Y => y + s) w)) t c <->
  partial_function_graph (ker r) (join (y, z), t) c).
rewrite !partial_function_zero_extension_graph.
change ((B (0 : Y) r t /\ partial_function_graph w (y + t) c) \/
  (~ B (0 : Y) r t /\ c = 0) <->
  ((True /\ B (0 : Y) r t) /\ partial_function_graph dif (join (y, z), t) c) \/
  (~ (True /\ B (0 : Y) r t) /\ c = 0)).
rewrite /w !real_total_integrand_graph /slice_iterated_metric_difference /=
  euclidean_slice_translation_blocks.
by tauto.
Qed.

End SliceIteratedMetricKernel.
