(** Federer (1969), 4.3.3, p. 440: at a Lebesgue point of the scalar
    density, testing the normalized restriction to a shrinking ball
    gives the density times the scalar test value at the centre. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import RealMetricBackground NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions BorelRegularMeasureUP
  EuclideanBallVolume EuclideanClosedBallVolume TopologicalBorel
  MetricClosedBalls CenteredBallRelations LebesguePointBallMeans
  MeasureLebesgueSet MeasurableDistanceTo PartialFunctionUP PartialFunctionBasic
  PartialFunctionPostcomposition PartialExtendedOrderLoci PartialZeroExtension
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralComparison MeasureIntegralGraphEquivalence MeasurableFunctionUP
  MeasureSubsetIntegral MeasureExtendedCharacteristicIntegral
  CharacteristicFunctionUP RealSubsetIntegralGraph SummableSubsetRestriction
  SummableRealFunctionUP SummableRealArithmetic MapSliceLimitExtension.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SliceTopWeightedMean.
Variable R : realType.
Variable n : nat.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation I := (@real_total_integrand R X).
Local Notation B y r := (@metric_closed_ball R [the metricType R of X] y r).
Local Notation vol r := (euclidean_unit_ball_volume R n * r ^+ n).

(** Source for [slice_top_cutoff]: supporting presentation of the
    restriction to a closed ball in Federer 4.3.3, p. 440, using 2.4.10. *)
Local Definition slice_top_cutoff (A : set X) (f : X -> R) x :=
  if pselect (A x) then f x else 0.

(** Source for [slice_top_cutoff_on]: value of the restriction on the
    ball in Federer 4.3.3, p. 440, by 2.4.10. Supporting lemma. *)
Local Lemma slice_top_cutoff_on (A : set X) (f : X -> R) x :
  A x -> slice_top_cutoff A f x = f x.
Proof. by move=> hx; rewrite /slice_top_cutoff; case: pselect. Qed.

(** Source for [slice_top_cutoff_off]: value of the restriction off the
    ball in Federer 4.3.3, p. 440, by 2.4.10. Supporting lemma. *)
Local Lemma slice_top_cutoff_off (A : set X) (f : X -> R) x :
  ~ A x -> slice_top_cutoff A f x = 0.
Proof. by move=> hx; rewrite /slice_top_cutoff; case: pselect. Qed.

(** Source for [slice_top_cutoff_integral]: supporting integral equality
    for 4.3.3, p. 440, from the zero-extension definition of 2.4.10. *)
Local Lemma slice_top_cutoff_integral (A : set X) (f : X -> R) J :
  is_measure_subset_integral Leb A (I f) J <->
  is_measure_integral Leb (I (slice_top_cutoff A f)) J.
Proof.
apply: real_subset_integral_total=> x hx;
  by rewrite /slice_top_cutoff; case: pselect.
Qed.

(** Source for [slice_top_ball_volume]: supporting normalization of the
    closed-ball means of Federer 4.3.3, p. 440, including degree zero. *)
Local Lemma slice_top_ball_volume (y : X) r :
  0 < r -> Leb (B y r) = (vol r)%:E /\ 0 < vol r.
Proof.
move=> hr; split.
  exact: euclidean_closed_ball_normalized_volume (ltW hr).
exact: mulr_gt0 (euclidean_unit_ball_volumeE R n).2 (exprn_gt0 n hr).
Qed.

(** Source for [slice_top_constant_ball_integral]: supporting integration
    of constant real functions on the balls of Federer 4.3.3, p. 440. *)
Local Lemma slice_top_constant_ball_integral (y : X) r c :
  0 < r ->
  is_measure_integral Leb
    (I (slice_top_cutoff (B y r) (fun _ => c))) (c * vol r)%:E.
Proof.
move=> hr.
have hMeas : measure_measurable Leb (B y r).
  exact: (@borel_regular_borel_measurable R [the topologicalType of X]
    Leb hLeb (euclidean_lebesgue_borel_regular R n) (B y r)
    (@closed_borel_set [the topologicalType of X] _
      (@metric_closed_ball_closed R [the metricType R of X] y r))).
pose chi := slice_top_cutoff (B y r) (fun _ => 1).
have hChi : is_characteristic_function (B y r) chi.
  constructor=> x hx; by rewrite /chi /slice_top_cutoff; case: pselect.
have hOne := measure_total_characteristic_integral hLeb hChi hMeas.
rewrite (slice_top_ball_volume y hr).1 in hOne.
have hOne' : is_measure_integral Leb (I chi) (vol r)%:E.
  apply: (measure_integral_graph_equivalent _ hOne)=> x z.
  by rewrite real_total_integrand_graph.
have hScale := @real_total_integral_scale R X Leb hLeb chi (vol r) c hOne'.
have -> : slice_top_cutoff (B y r) (fun _ => c) = (fun x => c * chi x).
  apply: funext=> x.
  case: (pselect (B y r x))=> hx.
  - rewrite (characteristic_on_set hChi hx) mulr1 /slice_top_cutoff.
    by case: pselect.
  - rewrite (characteristic_off_set hChi hx) mulr0 /slice_top_cutoff.
    by case: pselect.
exact: hScale.
Qed.

(** Source for [slice_top_scalar_distance]: supporting reading of
    the Lebesgue-point integrand in Federer 4.3.3, p. 440, by 2.9.9. *)
Local Lemma slice_top_scalar_distance (q : X -> R) y x z :
  partial_function_graph
    (partial_distance_to
      (partial_function_total (fun x => (q x : real_line_metric R)))
      (q y : real_line_metric R)) x z <->
  partial_function_graph (I (fun x => `|q x - q y|)) x z.
Proof.
rewrite /partial_distance_to real_total_integrand_graph.
change ((exists a : real_line_metric R,
  (q x : real_line_metric R) = a /\ (mdist a (q y : real_line_metric R))%:E = z)
  <-> (`|q x - q y|)%:E = z).
split; first by move=> [a [<-]]; rewrite real_line_metric_distanceE.
by move=> hz; exists (q x : real_line_metric R); rewrite real_line_metric_distanceE.
Qed.

(** Source for [slice_top_ball_distance_integrable]: the mean error in
    Federer 4.3.3, p. 440, has a finite integral on each closed ball,
    since the original density is summable. Supporting lemma. *)
Local Lemma slice_top_ball_distance_integrable (q : X -> R) y r :
  is_measure_summable Leb (I q) -> 0 < r ->
  exists J : R, is_measure_subset_integral Leb (B y r)
    (partial_distance_to
      (partial_function_total (fun x => (q x : real_line_metric R)))
      (q y : real_line_metric R)) J%:E.
Proof.
move=> hq hr.
have hMeas : measure_measurable Leb (B y r).
  exact: (@borel_regular_borel_measurable R [the topologicalType of X]
    Leb hLeb (euclidean_lebesgue_borel_regular R n) (B y r)
    (@closed_borel_set [the topologicalType of X] _
      (@metric_closed_ball_closed R [the metricType R of X] y r))).
have [a ha] := summable_measurable_zero_extension hLeb hMeas hq.
have ha' := (slice_top_cutoff_integral (B y r) q a%:E).1 ha.
have hConst := slice_top_constant_ball_integral y (q y) hr.
have hDiff := @real_total_integral_subtract R X Leb hLeb _ _ _ _ ha' hConst.
have hDiffSum : summable_real_functions Leb (fun x =>
    slice_top_cutoff (B y r) q x -
    slice_top_cutoff (B y r) (fun _ => q y) x).
  by exists (a - q y * vol r).
have hSummable := @summable_real_absolute R X Leb hLeb _ hDiffSum.
have [J hJ] := hSummable.
have hCut : is_measure_subset_integral Leb (B y r)
    (I (fun x => `|q x - q y|)) J%:E.
  apply: (@real_subset_integral_total R X Leb (B y r) _ _ _ _ _).2 hJ.
  - by move=> x hx; rewrite !(slice_top_cutoff_on _ hx).
  - by move=> x hx; rewrite !(slice_top_cutoff_off _ hx) subrr normr0.
exists J.
apply: (@measure_integral_graph_equivalent R X Leb _ _ _ _ hCut)=> x z.
rewrite !partial_function_zero_extension_graph.
by rewrite slice_top_scalar_distance.
Qed.

(** Source for [slice_top_integral_le]: real-integral comparison
    underlying the pointwise slice calculation in Federer 4.3.3,
    p. 440, by 2.4.4(5). Supporting lemma. *)
Local Lemma slice_top_integral_le (u v : X -> R) a b :
  is_measure_integral Leb (I u) a%:E ->
  is_measure_integral Leb (I v) b%:E ->
  (forall z, u z <= v z) -> a <= b.
Proof.
move=> hu hv huv; rewrite -lee_fin.
apply: (measure_integral_monotone hLeb hu hv).
apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_true hLeb)).
move=> z _; exists (u z)%:E, (v z)%:E.
by rewrite !real_total_integrand_graph lee_fin.
Qed.

(** Source for [slice_top_weighted_mean_at]: scalar mean limit in
    Federer 4.3.3, p. 440, at every Lebesgue point of the original
    density q. The bounded multiplier w is the scalar coefficient of
    the test form, continuous at the centre. Supporting lemma. *)
Theorem slice_top_weighted_mean_at (q w : X -> R) (y : X) (M : R)
    (J : R -> R) :
  is_measure_summable Leb (I q) ->
  0 <= M -> (forall z, `|w z| <= M) ->
  (forall e : R, 0 < e -> exists d : R, 0 < d /\
    forall r z, 0 < r -> r < d -> B y r z -> `|w z - w y| <= e) ->
  measure_lebesgue_set Leb (@centered_closed_ball_relation R
    [the metricType R of X])
    (partial_function_total (fun x => (q x : real_line_metric R))) y ->
  (forall r, 0 < r -> is_measure_subset_integral Leb (B y r)
    (I (fun z => q z * w z)) (J r)%:E) ->
  map_slice_radial_limit (fun r => (vol r)^-1 * J r) (q y * w y).
Proof.
move=> hq hM hw hCont hy hJ eta heta.
pose e := eta / (2 * (M + `|q y| + 1)).
have hDen : 0 < 2 * (M + `|q y| + 1) by have := normr_ge0 (q y); lra.
have he : 0 < e := divr_gt0 heta hDen.
have hsmall : M * e + `|q y| * e < eta.
  have <- : e * (2 * (M + `|q y| + 1)) = eta.
    by rewrite /e divfK // gt_eqF.
  rewrite -mulrDl mulrC ltr_pM2l //.
  have := normr_ge0 (q y); lra.
(* The Lebesgue-point condition of Federer 2.9.9, p. 156. *)
have hL := @lebesgue_point_ball_mean_small R [the metricType R of X]
  [the metricType R of real_line_metric R] Leb _
  (fun x => (q x : real_line_metric R)) y (fun r => vol r)
  (fun r hr => ex_intro _ r (conj hr erefl))
  (fun r hr => (slice_top_ball_volume y hr).1)
  (fun r hr => (slice_top_ball_volume y hr).2)
  (fun r hr => slice_top_ball_distance_integrable y hq hr) hy.
have [d1 [hd1 hD1]] := hL e he.
have [d2 [hd2 hD2]] := hCont e he.
exists (Num.min d1 d2); split; first by rewrite lt_min hd1 hd2.
move=> r hr; rewrite lt_min=> /andP [hr1 hr2].
have hvol := (slice_top_ball_volume y hr).2.
have [a [ha hs]] := hD1 r hr hr1.
have ha' : is_measure_subset_integral Leb (B y r)
    (I (fun z => `|q z - q y|)) a%:E.
  apply: (@measure_integral_graph_equivalent R X Leb _ _ _ _ ha)=> z v.
  by rewrite !partial_function_zero_extension_graph slice_top_scalar_distance.
have hA := (slice_top_cutoff_integral _ _ _).1 ha'.
have hB := (slice_top_cutoff_integral _ _ _).1 (hJ r hr).
have hC := slice_top_constant_ball_integral y (q y * w y) hr.
(* Linearity and comparison of the finite integrals in 2.4.4(3)–(5), p. 82. *)
have hDif := @real_total_integral_subtract R X Leb hLeb _ _ _ _ hB hC.
have hMdist := @real_total_integral_scale R X Leb hLeb _ a M hA.
have hOsc := slice_top_constant_ball_integral y (`|q y| * e) hr.
have hBound := @real_total_integral_add R X Leb hLeb _ _ _ _ hMdist hOsc.
have hEstimate z : B y r z ->
    `|q z * w z - q y * w y| <= M * `|q z - q y| + `|q y| * e.
  move=> hz.
  have -> : q z * w z - q y * w y =
      (q z - q y) * w z + q y * (w z - w y) by ring.
  apply: le_trans (ler_normD _ _) _.
  rewrite !normrM.
  apply: lerD.
    by rewrite (mulrC M); exact: (ler_wpM2l (normr_ge0 (q z - q y)) (hw z)).
  exact: (ler_wpM2l (normr_ge0 (q y)) (hD2 r z hr hr2 hz)).
have hPlus : J r - q y * w y * vol r <= M * a + `|q y| * e * vol r.
  apply: (slice_top_integral_le hDif hBound)=> z.
  case: (pselect (B y r z))=> hz.
    by rewrite !(slice_top_cutoff_on _ hz);
      exact: le_trans (ler_norm _) (hEstimate z hz).
  by rewrite !(slice_top_cutoff_off _ hz) !mulr0 addr0 subrr.
have hNeg := @real_total_integral_scale R X Leb hLeb _ _ (-1) hDif.
have hMinus : -1 * (J r - q y * w y * vol r) <= M * a + `|q y| * e * vol r.
  apply: (slice_top_integral_le hNeg hBound)=> z.
  case: (pselect (B y r z))=> hz.
    rewrite !(slice_top_cutoff_on _ hz) mulN1r.
    have hNegNorm := ler_norm (- (q z * w z - q y * w y)).
    rewrite normrN in hNegNorm.
    exact: le_trans hNegNorm (hEstimate z hz).
  by rewrite !(slice_top_cutoff_off _ hz) !mulr0 addr0 subrr mulr0.
have hErr : `|J r - q y * w y * vol r| <= M * a + `|q y| * e * vol r.
  apply/ler_normlP; split; first by move: hMinus; rewrite mulN1r.
  exact: hPlus.
have hvol0 : vol r != 0 by rewrite (gt_eqF hvol).
have -> : (vol r)^-1 * J r - q y * w y =
    (J r - q y * w y * vol r) * (vol r)^-1.
  by rewrite mulrBl -[(q y * w y * vol r) * (vol r)^-1]mulrA
    (divff hvol0) mulr1 [J r * _]mulrC.
rewrite normrM normfV (ger0_norm (ltW hvol)).
have hInv : 0 <= (vol r)^-1 by rewrite invr_ge0; exact: ltW hvol.
apply: le_lt_trans (ler_wpM2r hInv hErr) _.
rewrite mulrDl -[(_ * vol r) * (vol r)^-1]mulrA (divff hvol0) mulr1.
apply: le_lt_trans hsmall; apply: lerD; last exact: lexx.
by rewrite -mulrA; exact: (ler_wpM2l hM (ltW hs)).
Qed.
End SliceTopWeightedMean.
