(** Federer (1969), 4.5.9(7), pp. 482 and 489. The measures projected
    in the application of 4.5.8 are Radon. Each compact restriction of
    the original measure admits a proper pushforward. Intersecting its
    Borel hulls makes the full pushforward Borel regular, and the base
    domination gives local finiteness. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom MeasureUP MeasureBasic MeasureFiniteClosure
  MeasurePushforward MeasureBijectionCoordinateTransport MeasureRestriction
  MeasureRestrictionSupport
  MeasureContinuityBelow SetSequenceDisjointification ExtendedRealLimitBounds
  PushforwardMeasurableSets RadonMeasureUP RadonBorelRegularity
  RadonCompactRestriction RadonCarriedProperPushforward BorelRegularMeasureUP
  CountableLocalFiniteMetricRadon TopologicalBorel BorelFunctionUP
  BorelFunctionBasic IsotropyGroupTopology CompactPushforwardSupport
  RealNormUP NormMetric NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  SmoothDomainCompactOpenCover MetricClosedBalls EuclideanNormClosedBalls
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP NormalTopSlab NormalTopSlabForm
  NormalTopStatement NormalTopIntegrable.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section RadonPushforwardCompactCover.
Variable R : realType.
Variables X Y : topologicalType.
Variable mu : set X -> \bar R.
Hypotheses (hm : is_measure mu) (hr : is_radon_measure mu).
Variable f : X -> Y.
Hypothesis hf : continuous f.
Hypotheses (hY : hausdorff_space Y) (hLocal : locally_compact (@setT Y)).
Variable C : nat -> set X.
Hypotheses (hC : forall j, compact (C j))
  (hCover : setT `<=` \bigcup_j C j).
Arguments hC : clear implicits.
Arguments hCover : clear implicits.
Local Notation rho := (measure_pushforward f mu).

(** Source for [radon_compact_cover_pushforward_borel_regular]:
    supporting Federer 4.5.9(7), p. 489, for the images of variation
    used in 4.5.8, p. 481. The proper image theorem of 2.2.17, p. 72,
    applies to each compact restriction. Continuity from below on
    the measurable inverse image of the resulting Borel hull gives
    equality with the actual image outer measure on the original set. *)
Lemma radon_compact_cover_pushforward_borel_regular :
  is_borel_regular_measure rho.
Proof.
have hPreOpen V : open V -> open (f @^-1` V) := (continuousP f).1 hf V.
constructor.
- move=> V hV.
  apply: (@pushforward_measurable_from_preimage R X Y mu f V).
  exact: (@radon_open_measurable R X mu hr (f @^-1` V) (hPreOpen V hV)).
- move=> A.
  pose K j := set_sequence_prefix C j.
  have hK j : compact (K j).
    elim: j => [|j ih]; first by rewrite /K set_sequence_prefix_zero;
      exact: compact0.
    rewrite /K set_sequence_prefix_succ.
    exact: (@compactU X (K j) (C j) ih (hC j)).
  have hKCover : setT `<=` \bigcup_j K j.
    move=> x hx; have [j _ hj] := hCover x hx.
    exists j.+1; first exact: I.
    exists j; [exact: ltnSn j | exact: hj].
  pose restricted j := measure_restrict mu (K j).
  pose image j := measure_pushforward f (restricted j).
  have hImage j : is_radon_measure (image j).
    have hRestr := @measure_restrict_is_measure R X mu hm (K j).
    have hRestrR := @radon_measure_compact_restriction R X mu hm hr
      (K j) (hK j).
    have hCarried : restricted j (~` K j) = 0.
      exact: (@measure_restrict_outside_null R X mu hm (K j)
        (~` K j) (fun _ hx => hx)).
    pose KT := [the topologicalType of set_type (K j)].
    have hKT : @compact KT setT.
      have h := @set_type_compact_preimage X (K j) (K j) (hK j)
        (fun _ hx => hx).
      have e : (set_val @^-1` K j : set KT) = setT.
        apply/seteqP; split; first exact: subsetT.
        by move=> x _; exact: set_valP.
      by rewrite e in h.
    have hOnK : continuous (fun x : KT => f (set_val x)).
      move=> x.
      exact: (@continuous_comp KT X Y (fun a : KT => (set_val a : X))
        f x (@set_type_val_continuous X (K j) x) (@hf (set_val x))).
    have hProper := @compact_source_continuous_map_proper KT Y
      (fun x => f (set_val x)) hKT hY hOnK.
    exact: (@carried_proper_radon_pushforward R X Y (restricted j)
      hRestr hRestrR (K j) hCarried f hf hY hLocal hProper).
  have hHull j : exists B : set Y, A `<=` B /\
      borel_set B /\ image j A = image j B.
    have hM := measure_pushforward_is_measure f (measure_restrict_is_measure
      hm (K j)).
    exact: (@borel_regular_cover R Y (image j)
      (radon_borel_regular hM (hImage j)) A).
  have [G hG] := choice hHull.
  pose B := \bigcap_j G j.
  have hAB : A `<=` B by move=> x hx j _; exact: (hG j).1 x hx.
  have hB : borel_set B.
    apply: borel_set_countable_intersection; first exact: countableP.
    - by exists 0%N.
    - by move=> j _; exact: (hG j).2.1.
  exists B; split; first exact: hAB.
  split; first exact: hB.
  have hRho := measure_pushforward_is_measure f hm.
  apply/eqP; rewrite eq_le (measure_mono hRho hAB) /=.
  pose F j := K j `&` (f @^-1` B).
  have hFMeas j : measure_measurable mu (F j).
    apply: (@measure_measurable_intersection R X mu hm).
    - exact: (@radon_compact_measurable R X mu hm hr (K j) (hK j)).
    - apply: (@borel_regular_borel_measurable R X mu hm
        (radon_borel_regular hm hr)).
      exact: (borel_function_preimage (continuous_borel_function hf) hB).
  have hMono i j : (i <= j)%N -> F i `<=` F j.
    by move=> hij x [hi hx]; split=> //;
      exact: (@set_sequence_prefix_mono X C i j hij x hi).
  have eF : (\bigcup_j F j) = (f @^-1` B).
    apply/seteqP; split; first by move=> x [j _ [_ hx]].
    move=> x hx; have [j _ hj] := hKCover x Logic.I.
    by exists j; split.
  change (rho B <= rho A).
  rewrite /measure_pushforward -eF.
  have hLimit := @measure_continuity_below R X mu hm F hFMeas hMono.
  apply: (extended_order_limit_upper_bound hLimit.2) => j.
  change (image j B <= rho A).
  have hBG : B `<=` G j by move=> x hx; exact: hx j Logic.I.
  have hM := measure_pushforward_is_measure f
    (measure_restrict_is_measure hm (K j)).
  apply: le_trans (measure_mono hM hBG) _.
  change (image j (G j) <= rho A).
  rewrite -(hG j).2.2.
  apply: (@measure_mono R X mu hm (K j `&` (f @^-1` A)) (f @^-1` A)).
  by move=> x [_ hx].
Qed.
End RadonPushforwardCompactCover.

(** Source for [radon_compact_cover_pushforward_dominated]:
    the image measures in Federer 4.5.9(7), p. 489, are Radon by
    their domination on the base in the sense of 2.2.5, pp. 62-63.
    Local finiteness comes from the dominating Radon measure; compact
    inner regularity follows by imaging compact subsets of open
    inverse images. *)
Lemma radon_compact_cover_pushforward_dominated (R : realType)
    (X : topologicalType) (Y : metricType R)
    (mu : set X -> \bar R) (nu : set Y -> \bar R) (f : X -> Y)
    (C : nat -> set X) (W : nat -> set Y) :
  is_measure mu -> is_radon_measure mu -> is_radon_measure nu ->
  continuous f -> (forall j, compact (C j)) ->
  setT `<=` \bigcup_j C j ->
  (forall j, open (W j) /\ nu (W j) < +oo) ->
  setT `<=` \bigcup_j W j ->
  (forall A, measure_pushforward f mu A <= nu A) ->
  is_radon_measure (measure_pushforward f mu).
Proof.
move=> hm hr hNu hf hC hCover hW hWCover hDom.
pose rho := measure_pushforward f mu.
have hRho := measure_pushforward_is_measure f hm.
have hBorel := @radon_compact_cover_pushforward_borel_regular
  R X Y mu hm hr f hf (radon_hausdorff hNu) (radon_locally_compact hNu)
  C hC hCover.
constructor.
- exact: radon_hausdorff hNu.
- exact: radon_locally_compact hNu.
- move=> K hK; exact: le_lt_trans (hDom K) (radon_compact_finite hNu hK).
- exact: borel_regular_open_measurable hBorel.
- move=> V hV c hc.
  have hPreOpen := (continuousP f).1 hf V hV.
  apply: (@radon_inner_least R X mu hr (f @^-1` V) hPreOpen c).
  move=> K hK hKV.
  have hImage : compact (f @` K) :=
    continuous_compact (continuous_subspaceT hf) hK.
  have hImageV : f @` K `<=` V by move=> y [x hx <-]; exact: hKV x hx.
  apply: le_trans _ (hc _ hImage hImageV).
  apply: (@measure_mono R X mu hm K (f @^-1` (f @` K))).
  by move=> x hx; exists x.
- have hRhoW j : open (W j) /\ rho (W j) < +oo.
    split; first exact: (hW j).1.
    exact: le_lt_trans (hDom (W j)) (hW j).2.
  exact: (@countable_finite_open_cover_outer_infimum R Y rho W
    hRho hBorel hRhoW hWCover).
Qed.

(** Source for [subgraph_normal_top_image_radon]: the actual projection
    in Federer 4.5.8, p. 481, has Radon image measure under the
    domination established on pp. 488-489 of 4.5.9. The source is
    the whole-space current domain and the base is the original
    Euclidean space, including dimension zero. *)
Lemma subgraph_normal_top_image_radon (R : realType) n
    (mu : set (current_domain R (n + 1) setT) -> \bar R)
    (nu : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))) -> \bar R) :
  is_measure mu -> is_radon_measure mu -> is_measure nu ->
  is_radon_measure nu -> (forall A, @normal_top_image R n mu A <= nu A) ->
  is_radon_measure (@normal_top_image R n mu).
Proof.
move=> hm hr hn hNu hDom.
pose N := (n + 1)%N.
pose NX := inner_norm (@euclidean_inner_productP R N).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R N).
pose EZ := real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
have [C [V [hC [hV [hVC [hCover hVCover]]]]]] :=
  @smooth_domain_compact_open_cover R (R_n R N) NX hNX N
    (@coordinate_basis R N) (@coordinate_basisP R N) setT
    (@normal_top_whole_interior R n).
pose o : EZ := (0%R : R_n R n).
pose W j := [set x : EZ | (mdist o x < j.+1%:R)%R].
have hW j : @open EZ (W j) /\ nu (W j) < +oo.
  split; first exact: (@metric_open_ball_open R EZ o j.+1%:R).
  have hK : @compact EZ (metric_closed_ball o j.+1%:R) :=
    @euclidean_norm_closed_ball_compact R n o j.+1%:R.
  apply: le_lt_trans _ (@radon_compact_finite R EZ nu hNu _ hK).
  apply: (measure_mono hn) => x hx.
  exact: ltW hx.
have hWCover : setT `<=` \bigcup_j W j.
  move=> x _.
  pose j := Num.bound (mdist o x).
  have hj : (mdist o x < j%:R)%R := archi_boundP (mdist_ge0 o x).
  exists j=> //; apply: lt_le_trans hj _.
  by rewrite ler_nat leqnSn.
exact: (@radon_compact_cover_pushforward_dominated R
  (current_domain R N setT) EZ mu nu _ C W hm hr hNu
  (@normal_top_lower_continuous R n) hC hCover hW hWCover hDom).
Qed.

(** Source for [subgraph_normal_top_variation_image_radon]:
    projected original current variation in the hypotheses of Federer
    4.5.8, p. 481, as applied in 4.5.9(7), p. 489. The source measure
    is the normalized integration representation of the current
    (4.1.7, p. 357). *)
Lemma subgraph_normal_top_variation_image_radon (R : realType)
    (h2 : (1 + 1 : R)%R != 0%R) n m
    (P : @current_space R h2 (n + 1) setT
      (@normal_top_whole_interior R n) m)
    (hP : @is_integration_representable_current R h2 (n + 1) m setT
      (@normal_top_whole_interior R n) P)
    (nu : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))) -> \bar R) :
  is_measure nu -> is_radon_measure nu ->
  (forall A, @normal_top_image R n (@normal_top_variation R h2 n m P) A
    <= nu A) ->
  is_radon_measure (@normal_top_image R n (@normal_top_variation R h2 n m P)).
Proof.
rewrite (normal_top_variation_represented hP).
have hL := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 (n + 1) m setT
    (@normal_top_whole_interior R n) P hP).
exact: (@subgraph_normal_top_image_radon R n _ _
  (distribution_representation_measure hL)
  (distribution_representation_radon hL)).
Qed.

(** Source for [subgraph_normal_top_variation_image_ambient]:
    the projection of original variation in Federer 4.5.8, p. 481,
    equals the projection of its full ambient presentation used for
    the estimates of 4.5.9, p. 488, by 2.1.2, p. 54. *)
Lemma subgraph_normal_top_variation_image_ambient (R : realType)
    (h2 : (1 + 1 : R)%R != 0%R) n m
    (P : @current_space R h2 (n + 1) setT
      (@normal_top_whole_interior R n) m)
    (hP : @is_integration_representable_current R h2 (n + 1) m setT
      (@normal_top_whole_interior R n) P) :
  @normal_top_image R n (@normal_top_variation R h2 n m P) =
  measure_pushforward (@normal_top_projection R n)
    (@CurrentOpenAmbientVariation.value R h2 (n + 1) m setT
      (@normal_top_whole_interior R n) P hP).
Proof.
by rewrite (normal_top_variation_represented hP)
  current_open_ambient_variation_actual /normal_top_image
  measure_pushforward_composition.
Qed.
