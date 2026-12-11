(** Hajłasz (2000), proof of Lemma 10, p. 236: Lebesgue points of
    an L_q function on R^n, Federer (1969), 2.9.9, pp. 156–157, and
    the convergence of its means on the open balls U(x,s) at such a
    point (blueprint, Lemmas 2.4 and 2.5). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP NormMetric NormDifferentialUP
  HilbertFormCompactness EuclideanLebesgueDimensions EuclideanBallVolume
  EuclideanLebesgueBoxes EuclideanClosedBallGrowth EuclideanClosedBallVolume
  EuclideanNormClosedBalls EuclideanDistributionMeasureContext
  InnerNormedTopology TopologicalBorel MetricClosedBalls SmoothCompactSet
  PartialFunctionUP PartialFunctionBasic PartialFunctionPostcomposition
  PartialZeroExtension PartialAbsolutePartsGraph PartialExtendedOrderLoci
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MeasurableFunctionUP MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureIntegralComparison
  MeasureIntegralAbsolute MeasureSubsetIntegral RestrictedIntegralIdentity
  SummableRealFunctionUP SummableRealArithmetic FiniteMeasureBoundedNorm
  TotalScalarLpUP TotalLoneSummability MeasurableDistanceTo
  MeasureDerivationContext CoveringFamilyUP MeasureLebesgueSet
  CenteredBallRelations NormedLebesguePoints LocalUniquenessExample
  CurrentLipschitzLebesgueActionLebesguePoints LocallyIntegrableVectorFieldUP
  EuclideanLocalDistanceMeans.
From GT2001 Require Import MollificationLpRestriction SobolevLonePassage.
From Hajlasz2000 Require Import HajlaszBallMeans.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LebesguePoints.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation ST := (real_norm_metric_space GS).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation V := (@centered_closed_ball_relation R [the metricType R of XT]).
Local Notation B c s := (hajlasz_ball c s).
Local Notation mu c s := (measure_restrict Leb (B c s)).
Local Notation Int c s f a :=
  (is_measure_integral (mu c s) (real_total_integrand f) a%:E).
Local Notation mass s := (@hajlasz_ball_mass R n s).
Local Notation C := (@euclidean_closed_unit_volume R n).

(** Source for [hajlasz_lebesgue_point]: x is a Lebesgue point of v
    with respect to the centred closed balls, Federer 2.9.9,
    pp. 156–157, with exponent one. *)
Definition hajlasz_lebesgue_point (v : X -> R) (x : X) : Prop :=
  @measure_lebesgue_set R [the metricType R of XT] [the metricType R of ST]
    Leb V (partial_function_total (v : XT -> ST)) x.

(** Source for [hajlasz_closed_unit_volume_le]: the closed unit
    ball has measure at most alpha(n), Federer 2.7.16, p. 135. *)
Lemma hajlasz_closed_unit_volume_le : C <= euclidean_unit_ball_volume R n.
Proof.
have h := @euclidean_closed_ball_volume_upper R n (0 : T) 1 ler01.
rewrite expr1n mulr1 (euclidean_closed_unit_volume_laws R n).1 in h.
by rewrite -lee_fin.
Qed.

Variables (q : R) (v : X -> R).
Hypotheses (hq : 1 <= q)
  (hv : total_scalar_lp (measure_restrict Leb (setT : set T)) q%:E v).

(** Source for [hajlasz_lp_measurable]: an element of L_q(L^n) is
    L^n measurable, Federer 2.4.12, p. 86. *)
Lemma hajlasz_lp_measurable :
  is_measure_measurable_function Leb (partial_function_total (v : XT -> ST)).
Proof. by have := hv.2.1; rewrite hajlasz_restrict_whole. Qed.

(** Source for [hajlasz_lp_bounded_summable]: an element of
    L_q(L^n) is summable on every L^n measurable set of finite
    measure, Federer 2.4.19, p. 91; blueprint, proof of Lemma 2.4. *)
Lemma hajlasz_lp_bounded_summable (A : set T) :
  measure_measurable Leb A -> (Leb A < +oo)%E ->
  summable_real_functions (measure_restrict Leb A) v.
Proof.
move=> hA hfin.
have hv' := hv; rewrite hajlasz_restrict_whole in hv'.
have [hLA _] := @gt_7_2_restriction_lp_bound R T Leb hLeb q hq A hA v hv'.
have hmA := measure_restrict_is_measure hLeb A.
pose m := fine (Leb A).
have hm0 : 0 <= m := fine_ge0 (measure_nonnegative hLeb A).
have hmE : measure_restrict Leb A setT = m%:E.
  rewrite /measure_restrict setIT /m fineK //.
  by rewrite ge0_fin_numE ?(measure_nonnegative hLeb A).
apply: (total_lone_summable_real hmA).
case: (ltP 1 q)=> hq1.
- exact: (@gt_7_5_finite_mass_lone R T _ hmA q hq1 m v hm0 hmE hLA).
have e1 : q = 1 by apply/eqP; rewrite eq_le hq1 hq.
by rewrite e1 in hLA.
Qed.

(** Source for [hajlasz_lp_absolute_subset_integral]: the integral of
    |v| on a measurable set of finite measure, as a subset integral of
    Federer 2.4.10, p. 85. *)
Lemma hajlasz_lp_absolute_subset_integral (A : set T) :
  measure_measurable Leb A -> (Leb A < +oo)%E -> exists a : R,
    is_measure_integral Leb (partial_function_zero_extension 0%E A
      (real_total_integrand (fun x => `|v x|))) a%:E.
Proof.
move=> hA hfin.
have hmA := measure_restrict_is_measure hLeb A.
have [a ha] := summable_real_absolute hmA (hajlasz_lp_bounded_summable hA hfin).
by exists a; exact: (restricted_integral_zero_extension_iff hLeb _ _ hA).1 ha.
Qed.

(** Source for [hajlasz_lp_lebesgue_points]: Federer 2.9.9,
    pp. 156–157: L^n almost every point is a Lebesgue point of v;
    blueprint, Lemma 2.4. *)
Lemma hajlasz_lp_lebesgue_points :
  measure_almost_everywhere Leb [set x | hajlasz_lebesgue_point v x].
Proof.
have [D [hDc hDd]] := @scalar_norm_separable R.
have hctx := @current_lipschitz_lebesgue_action_derivation_context R n.
apply: (@federer_2_9_9 R [the metricType R of XT] R^o NS GS Leb V
  (partial_function_total (v : XT -> ST)) D hctx hajlasz_lp_measurable hDc hDd).
move=> A hAb hA.
have hfin :=
  derivation_measure_bounded_finite (derivation_context_measure hctx) hAb.
have [a ha] := hajlasz_lp_absolute_subset_integral hA hfin.
exists a; apply: (measure_integral_graph_equivalent _ ha)=> x z.
rewrite !partial_function_zero_extension_graph real_total_integrand_graph.
split; move=> [[hx hz]|hx]; (try by right); left; split=> //.
- by exists (v x); split.
- by move: hz=> [y [hy <-]]; rewrite -(hy : v x = y).
Qed.

(** Source for [hajlasz_lp_locally_integrable]: an element of
    L_q(L^n) has finite norm integral on compact sets, the input
    condition of Federer 4.1.2, p. 347. *)
Lemma hajlasz_lp_locally_integrable :
  @is_locally_integrable_vector_field R X R^o NX NS GX GS Leb v.
Proof.
constructor; first exact: hajlasz_lp_measurable.
move=> K.
pose Kc := smooth_compact_carrier K.
have hKc := smooth_compact_is_compact K.
have hKm : measure_measurable Leb Kc.
  apply: euclidean_distribution_measure_borel.
  exact: closed_borel_set (compact_closed (@metric_hausdorff R XT) hKc).
have hKT : @compact T Kc.
  have h := continuous_compact
    (continuous_subspaceT (@euclidean_distribution_norm_to_inner R n)) hKc.
  change (@compact T ((fun x : X => x) @` Kc)) in h.
  by rewrite image_id in h.
have [a ha] := hajlasz_lp_absolute_subset_integral hKm
  (euclidean_compact_finite hKT).
exists a; apply: (measure_integral_graph_equivalent _ ha)=> x y.
rewrite real_total_integrand_graph.
case: pselect=> hx.
  by rewrite (partial_function_zero_extension_on _ _ _ hx)
    real_total_integrand_graph.
rewrite (partial_function_zero_extension_off _ _ _ hx).
by split=> [->|<-].
Qed.

(** Source for [hajlasz_lebesgue_point_mean]: at a Lebesgue point
    x of v the means of v on U(x,s) converge to v(x) as s tends to
    0; Federer 2.9.9, pp. 156–157, and 2.4.4(7), p. 82; blueprint,
    Lemma 2.5. *)
Lemma hajlasz_lebesgue_point_mean (x : X) : hajlasz_lebesgue_point v x ->
  forall eta : R, 0 < eta -> exists d : R, 0 < d /\
    forall s a, 0 < s -> s < d -> Int x s v a -> `|a/mass s-v x| <= eta.
Proof.
move=> hx eta heta.
have hBalls (r : R) : 0 < r -> V x (metric_closed_ball (x : XT) r).
  by move=> hr; exists r.
have [d [hd hD]] := @euclidean_lebesgue_point_ball_mean_small R n R^o NS GS v
  hajlasz_lp_locally_integrable V x hBalls hx eta heta.
exists d; split=> // s a hs hsd ha.
have [J [hJ hJs]] := hD s hs hsd.
have hM := measure_restrict_is_measure hLeb (B x s).
have hMass := hajlasz_ball_mass_positive n hs.
have hConst : Int x s (fun _ => v x) (v x*mass s).
  have h := @finite_measure_constant_integral R T (mu x s) hM (mass s) (v x)
    (hajlasz_ball_measure x hs).
  apply: (measure_integral_graph_equivalent _ h)=> z y.
  by rewrite real_total_integrand_graph.
have hDiff := real_total_integral_subtract hM ha hConst.
have [b [hb hab]] := measure_integral_absolute_bound hM hDiff.
have hb' := (restricted_integral_zero_extension_iff hLeb _ _
  (hajlasz_ball_lebesgue_measurable x s)).1 hb.
have hbJ : (b <= J%:E)%E.
  apply: (measure_integral_monotone hLeb hb' hJ).
  apply: (measure_almost_everywhere_mono hLeb _
    (measure_almost_everywhere_true hLeb)).
  move=> z _.
  pose e := (`|v z-v x|)%:E.
  have hDz : partial_function_graph (partial_distance_to
      (partial_function_total (v : XT -> ST)) (v x)) z e.
    by exists (v z); split=> //; rewrite /e real_norm_metric_distanceE.
  have hAz : partial_function_graph (partial_extended_function_absolute_value
      (real_total_integrand (fun y => v y-v x))) z e.
    exists ((v z-v x)%:E); split; first by rewrite real_total_integrand_graph.
    by rewrite /e abse_EFin.
  case: (pselect ((B x s) z))=> hzB.
    have hzC : metric_closed_ball (x : XT) s z.
      by rewrite euclidean_norm_closed_ballE /=; exact: ltW hzB.
    exists e, e; split; first exact/partial_function_zero_extension_on.
    by split; first exact/partial_function_zero_extension_on.
  have hz0 : (0 <= e)%E by rewrite lee_fin.
  case: (pselect (metric_closed_ball (x : XT) s z))=> hzC.
    exists 0%E, e; split; first exact/partial_function_zero_extension_off.
    by split; first exact/partial_function_zero_extension_on.
  exists 0%E, 0%E; split; first exact/partial_function_zero_extension_off.
  by split; first exact/partial_function_zero_extension_off.
have hAbs : `|a-v x*mass s| <= J.
  by rewrite -lee_fin; apply: le_trans hbJ; rewrite -abse_EFin.
have hJeta : J <= eta*mass s.
  have hCpos := (euclidean_closed_unit_volume_laws R n).2.
  have hCs : 0 < C*s^+n by rewrite mulr_gt0 ?exprn_gt0.
  rewrite ltr_pdivrMr // in hJs.
  apply: le_trans (ltW hJs) _.
  rewrite ler_pM2l // /hajlasz_ball_mass ler_pM2r ?exprn_gt0 //.
  exact: hajlasz_closed_unit_volume_le.
have e : a/mass s-v x = (a-v x*mass s)/mass s.
  by rewrite mulrBl mulfK // lt0r_neq0.
rewrite e normrM normfV (gtr0_norm hMass) ler_pdivrMr //.
exact: le_trans hAbs hJeta.
Qed.

(** Source for [hajlasz_lebesgue_point_bound]: at a Lebesgue point
    x of v, the integral of v on U(x,s) is at most
    (v(x)+eta) alpha(n) s^n for small s; blueprint, Lemma 2.5. *)
Lemma hajlasz_lebesgue_point_bound (x : X) : hajlasz_lebesgue_point v x ->
  forall eta : R, 0 < eta -> exists d : R, 0 < d /\
    forall s a, 0 < s -> s < d -> Int x s v a -> a <= (v x+eta)*mass s.
Proof.
move=> hx eta heta.
have [d [hd hD]] := hajlasz_lebesgue_point_mean hx heta.
exists d; split=> // s a hs hsd ha.
have hMass := hajlasz_ball_mass_positive n hs.
have h := le_trans (ler_norm _) (hD s a hs hsd ha).
by rewrite lerBlDl ler_pdivrMr in h.
Qed.
End LebesguePoints.
