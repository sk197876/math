(** Federer (1969), 4.3.5, pp. 442–443. Apply the norm-distance
    differentiation theorem 2.9.9 on almost every section, then
    Fubini to its measurable set of good centres. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology normedtype.
From Federer Require Import RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions EuclideanBlockCoordinates EuclideanBlockMeasure
  EuclideanBlockMeasurableFunctions EuclideanBlockIntegral EuclideanBallVolume MetricClosedBalls
  RealMetricBackground ExtendedRealOrderTopology PartialFunctionUP
  PartialFunctionBasic PartialFunctionPreimages PartialFunctionPrecomposition PartialFunctionPostcomposition
  PartialZeroExtension PartialExtendedOrderLoci MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureCountableClosure MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureIntegralUniqueness MeasureIntegralComparison
  MeasureSubsetIntegral MeasurePushforward PushforwardMeasurableSets MeasureSummableFiniteValues
  CountablyMeasurableUP CountablyMeasurableSubsets CountablyMeasurableProduct MeasurableFunctionUP
  MeasurableFunctionBorel TopologicalBorel CountableOrderIntervals
  MeasurableDistanceTo ZeroExtensionNonnegative SummableRealFunctionUP
  CountableOpenBaseUP SeparableMetricBaseSealed VectorDaniellWeakMeasurability
  ProductMeasure ProductSections ProductSetFubini ProductAlmostEverywhereSections
  PartialProductSections ProductSummableFubini ParameterizedIntegral ParameterizedIntegralLaws
  CartesianMeasureAlmost CenteredBallRelations CoveringFamilyUP MeasureLebesgueSet
  NormedLebesguePoints DistanceSubsetIntegral CoveringBallIntegralQuotientLimit
  CurrentLipschitzLebesgueActionLebesguePoints MapSliceBallForm ExtendedRealReciprocalBounds
  RationalRadiusBounds RealDilationSlack SliceIteratedScalarAverages
  SlicePropertiesFlatSummable SliceIteratedMetricKernel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIteratedFibreDifferentiation.
Variable R : realType.
Variables k l : nat.
Local Notation E d := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation EN d := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R d))).
Local Notation Y := (E k).
Local Notation Z := (E l).
Local Notation A := (E (k + l)).
Local Notation nu := (@euclidean_lebesgue_measure R k).
Local Notation mu := (@euclidean_lebesgue_measure R l).
Local Notation xi := (@euclidean_lebesgue_measure R (k + l)).
Local Notation hn := (euclidean_lebesgue_is_measure R k).
Local Notation hm := (euclidean_lebesgue_is_measure R l).
Local Notation hx := (euclidean_lebesgue_is_measure R (k + l)).
Local Notation prod := (product_measure hn hm).
Local Notation hp := (product_measure_is_measure hn hm).
Local Notation join := (@euclidean_block_join R k l).
Local Notation split_block := (@euclidean_block_split R k l).
Local Notation B y r := (@metric_closed_ball R [the metricType R of EN k] y r).
Local Notation vol r := (euclidean_unit_ball_volume R k * r ^+ k).
Variable V : lmodType R.
Variable N : V -> R.
Hypothesis hN : is_real_norm N.
Local Notation T := (real_norm_metric_space hN).
Variable F : A -> T.
Variable D : set T.
Hypotheses (hD : countable D) (hDense : dense D).
Hypothesis hF : is_measure_measurable_function xi (partial_function_total F).
Hypothesis hNorm : is_measure_summable xi (real_total_integrand (fun w => N (F w))).
Local Notation K z := (fun y : Y => F (join (y, z))).
Local Notation Dist y z := (real_total_integrand (fun t => N (K z t - K z y))).

(** Source for [slice_iterated_metric_sections]: the first Fubini
    application in the section argument of Federer 3.1.3(4), p. 213,
    used for the normed values in 4.3.5, p. 443. Balls of rational
    radius centred in a countable dense subset give a countable base. *)
Local Lemma slice_iterated_metric_sections :
  measure_almost_everywhere mu [set z |
    is_measure_measurable_function nu (partial_function_total (K z))].
Proof.
pose U := @SeparableMetricBase.value R [the metricType R of T] D hD hDense.
have hU := @SeparableMetricBase.laws R [the metricType R of T] D hD hDense.
have hG := euclidean_block_join_measurable_precompose hF.
pose S i := join @^-1` (F @^-1` U i).
have hS i : measure_measurable prod (S i).
  have h := measurable_function_open_preimage hG (countable_base_open hU i).
  by rewrite partial_function_precompose_preimage partial_function_total_preimage in h.
have hC : measure_countably_measurable prod setT := @product_whole_countably_measurable R
  [the choiceType of Y] [the choiceType of Z] nu mu hn hm
  (euclidean_lebesgue_countably_measurable R k) (euclidean_lebesgue_countably_measurable R l).
have hSec i : measure_almost_everywhere mu [set z | measure_measurable nu (K z @^-1` U i)].
  have hs := measurable_subset_countably_measurable hp (hS i) (fun _ _ => Logic.I) hC.
  exact: (product_set_fubini hs).2.1.
have hAll := measure_almost_everywhere_countable hm (countableP (@setT nat)) (fun i _ => hSec i).
apply: (measure_almost_everywhere_mono hm _ hAll)=> z hz.
change (is_measure_measurable_function nu (partial_function_total (K z))).
apply: (measurable_relative_countable_base hn (S := setT) (B := U)); first by [].
  move=> O hO t _ ht; have [i [hi hR]] := countable_base_refines hU hO ht.
  exists i; split=> //; by move=> t' [ht' _]; exact: hR t' ht'.
by move=> i; exact: hz i Logic.I.
Qed.

(** Source for [slice_iterated_distance_postcompose]: the pointwise
    flat-norm distance integrand used in Federer 4.3.5, p. 443, is
    the partial distance-to-value integrand in 2.9.9, p. 157. *)
Local Lemma slice_iterated_distance_postcompose (u : Y -> T) c :
  partial_distance_to (partial_function_total u) c =
  real_total_integrand (fun t => N (u t - c)).
Proof.
rewrite /partial_distance_to slice_total_postcompose slice_real_total_integrandE.
have e : (fun t => (mdist (u t) c)%:E) = (fun t => (N (u t - c))%:E).
  by apply: funext=> t; rewrite real_norm_metric_distanceE.
by rewrite e.
Qed.

(** Source for [slice_iterated_metric_fibre_limit]: the second
    differentiation in Federer 4.3.5, p. 443, is exactly 2.9.9,
    pp. 156–157, applied in the integrating coordinate block. *)
Local Lemma slice_iterated_metric_fibre_limit (z : Z) :
  is_measure_measurable_function nu (partial_function_total (K z)) ->
  is_measure_summable nu (real_total_integrand (fun t => N (K z t))) ->
  (forall y r, 0 < r -> exists J : R,
      is_measure_subset_integral nu (B y r) (Dist y z) J%:E) /\
  measure_almost_everywhere nu [set y | forall e, 0 < e -> exists d, 0 < d /\
    forall r J, 0 < r -> r < d ->
      is_measure_subset_integral nu (B y r) (Dist y z) J%:E -> J / vol r < e].
Proof.
move=> hMeas hSum.
pose u := K z.
have hB y r : 0 < r -> exists J : R,
    is_measure_subset_integral nu (B y r) (Dist y z) J%:E.
  move=> hr.
  have hA := slice_iterated_ball_measurable y r.
  have hMu := @map_slice_ball_volume R k y r (ltW hr).
  have hI := @slice_iterated_subset_scalar_integral_spec R [the choiceType of Y]
    nu hn (B y r) (fun t => N (u t)) hA hSum.
  have hI0 : is_measure_subset_integral nu (B y r)
      (partial_distance_to (partial_function_total u) (0 : T))
      (slice_iterated_subset_scalar_integral nu (B y r) (fun t => N (u t)))%:E.
    rewrite slice_iterated_distance_postcompose.
    have e : (fun t => N (u t - 0)) = (fun t => N (u t)).
      by apply: funext=> t; rewrite subr0.
    by rewrite e.
  have [J [hJ _]] := @distance_subset_integral_bound R [the choiceType of Y] [the metricType R of T]
    nu (partial_function_total u) (B y r) _ (vol r) 0 (u y) hn hMeas hA hMu hI0.
  by exists J; rewrite slice_iterated_distance_postcompose in hJ.
split; first exact: hB.
have hLocal (C : set Y) : @metric_set_bounded R [the metricType R of EN k] C ->
    measure_measurable nu C -> exists a : R,
    is_measure_subset_integral nu C (partial_function_postcompose (partial_function_total u)
      (fun v => ((N v)%:E : extended_real_line R))) a%:E.
  move=> _ hC; rewrite slice_total_postcompose -slice_real_total_integrandE.
  exists (slice_iterated_subset_scalar_integral nu C (fun t => N (u t))).
  exact: (@slice_iterated_subset_scalar_integral_spec R [the choiceType of Y]
    nu hn C (fun t => N (u t)) hC hSum).
pose ballRel := @centered_closed_ball_relation R [the metricType R of EN k].
have hLebesgue := @federer_2_9_9 R [the metricType R of EN k] V N hN nu ballRel
  (partial_function_total u) D (current_lipschitz_lebesgue_action_derivation_context R k)
  hMeas hD hDense hLocal.
apply: (measure_almost_everywhere_mono hn _ hLebesgue)=> y [a [ha hLim]].
change (u y = a) in ha; rewrite -ha in hLim.
have hVolume r : 0 < r -> exists m : R, nu (B y r) = m%:E /\ 0 < m.
  move=> hr; exists (vol r); split; first exact: (@map_slice_ball_volume R k y r (ltW hr)).
  by rewrite mulr_gt0 ?exprn_gt0 //; exact: (euclidean_unit_ball_volumeE R k).2.
have hInt r : 0 < r -> exists J : R, is_measure_subset_integral nu (B y r)
    (partial_distance_to (partial_function_total u) (u y)) J%:E.
  by move=> hr; rewrite slice_iterated_distance_postcompose; exact: hB y r hr.
have hq := covering_ball_integral_quotient_limit hVolume hInt hLim.
move=> e he; have [d [hd hSmall]] := hq e he.
exists d; split=> // r J hr hrd hJ.
have [J' [m [hM [_ [hJ' hClose]]]]] := hSmall r hr hrd.
rewrite slice_iterated_distance_postcompose in hJ'.
have hEq := EFin_inj (measure_integral_unique hJ' hJ).
have hMass := EFin_inj (etrans (esym (@map_slice_ball_volume R k y r (ltW hr))) hM).
rewrite -hEq hMass; move: hClose; rewrite subr0=> hClose.
exact: le_lt_trans (ler_norm _) hClose.
Qed.

(** Source for [slice_iterated_metric_distance_integral_mono]:
    the nonnegative distance integrals over nested closed balls
    are increasing, by Federer 2.4.4(5), pp. 82–83, and 2.4.10,
    p. 85. Used for the rational test of 3.1.3(1), pp. 212–213. *)
Local Lemma slice_iterated_metric_distance_integral_mono y z r s a b :
  r <= s ->
  is_measure_subset_integral nu (B y r) (Dist y z) a%:E ->
  is_measure_subset_integral nu (B y s) (Dist y z) b%:E ->
  (a%:E <= b%:E)%E.
Proof.
move=> hrs ha hb; apply: (measure_integral_monotone hn ha hb).
apply: (nonnegative_zero_extension_subset_order hn).
  by move=> t ht; exact: le_trans ht hrs.
apply: (measure_almost_everywhere_mono hn _ (measure_almost_everywhere_true hn))=> t _.
exists (N (K z t - K z y))%:E; split; first by rewrite real_total_integrand_graph.
change ((0%:E <= (N (K z t - K z y))%:E)%E).
rewrite lee_fin.
exact (real_seminorm_nonnegative hN.1 (K z t - K z y)).
Qed.

(** Source for [slice_iterated_metric_fibre_differentiation]: the
    final use of norm-distance differentiation in Federer 4.3.5,
    p. 443. The good centres have full product measure by 2.6.2(3),
    pp. 115–117. Their countable description uses the rational radii
    of 3.1.3(1), pp. 212–213. *)
Theorem slice_iterated_metric_fibre_differentiation :
  measure_almost_everywhere prod [set yz |
    (forall r, 0 < r -> exists J : R,
      is_measure_subset_integral nu (B yz.1 r) (Dist yz.1 yz.2) J%:E) /\
    (forall e, 0 < e -> exists d, 0 < d /\ forall r J, 0 < r -> r < d ->
      is_measure_subset_integral nu (B yz.1 r) (Dist yz.1 yz.2) J%:E -> J / vol r < e)].
Proof.
pose eps (i : nat) : R := (i.+1%:R)^-1.
have hEps i : 0 < eps i by rewrite /eps invr_gt0 ltr0n.
pose profile r := slice_iterated_metric_profile F r.
pose Low (r c : R) := partial_function_preimage (profile r)
  [set a : extended_real_line R | (a <= c%:E)%E].
pose P := \bigcap_j \bigcup_i \bigcap_(q in [set q : rat |
    0 < (ratr q : R) /\ ratr q < eps i])
    Low (ratr q) (eps j * vol (ratr q)).
have hP : measure_measurable xi P.
  apply: (measure_measurable_countable_intersection hx); first exact: countableP.
  move=> j _; apply: (measure_measurable_countable_union hx); first exact: countableP.
  move=> i _; apply: (measure_measurable_countable_intersection hx); first exact: countableP.
  move=> q _; apply: (measurable_function_borel_preimage hx
    (slice_iterated_metric_profile_measurable (ratr q) hD hDense hF)).
  have hClosed : closed [set a : extended_real_line R | (a <= (eps j * vol (ratr q))%:E)%E].
    exact: order_closed_lower_ray_closed.
  exact: closed_borel_set hClosed.
pose Fz (z : Z) := is_measure_measurable_function nu (partial_function_total (K z)) /\
  is_measure_summable nu (real_total_integrand (fun t => N (K z t))).
(* Exchange the product coordinates for the ordinary summable Fubini
   theorem, Federer 2.6.2(4), p. 115, and 2.6.5, pp. 119–120. *)
have [c hc] := hNorm.
have hG := euclidean_block_integral_transfer hc.
have hNsec : measure_almost_everywhere mu [set z |
    is_measure_summable nu (real_total_integrand (fun t => N (K z t)))].
  have h := (product_summable_fubini hG).2.
  have hFin := @measure_summable_finite_almost R [the choiceType of Z] mu hm _ (ex_intro _ c h).
  apply: (measure_almost_everywhere_mono hm _ hFin)=> z [a [ha hFinite]].
  exists (fine a); rewrite fineK //.
  have hA := (parameterized_integral_specification _ _ _ _).1 ha.
  apply: (measure_integral_graph_equivalent _ hA)=> t b.
  change (partial_function_graph (real_total_integrand (fun w => N (F w)))
    (join (t, z)) b <-> partial_function_graph (real_total_integrand (fun x => N (K z x))) t b).
  by rewrite !real_total_integrand_graph.
have hFz : measure_almost_everywhere mu Fz.
  have hBoth := @measure_almost_everywhere_and R [the choiceType of Z] mu hm _ _
    slice_iterated_metric_sections hNsec.
  exact hBoth.
pose Pprod := join @^-1` P.
have hPm : measure_measurable prod Pprod.
  rewrite -euclidean_block_measure; apply: pushforward_measurable_from_preimage.
  have e : split_block @^-1` Pprod = P.
    apply/seteqP; split=> x.
    - change (P (join (split_block x)) -> P x); by rewrite euclidean_block_splitK.
    - change (P x -> P (join (split_block x))); by rewrite euclidean_block_splitK.
  by rewrite e.
have hPsec : measure_almost_everywhere mu
    [set z | measure_almost_everywhere nu (product_horizontal_section Pprod z)].
  apply: (measure_almost_everywhere_mono hm _ hFz)=> z [hz hNz].
  have [hB hLim] := slice_iterated_metric_fibre_limit hz hNz.
  apply: (measure_almost_everywhere_mono hn _ hLim)=> y hy j _.
  have [d [hd hSmall]] := hy (eps j) (hEps j).
  have [i hi] := positive_reciprocal_nat_small hd.
  exists i; first exact: Logic.I.
  move=> q [hq0 hqi].
  have [J hJ] := hB y (ratr q) hq0.
  have hVal := @slice_iterated_metric_profile_value R k l [the metricType R of T]
    F (ratr q) y z J%:E hJ.
  rewrite /Low; exists J%:E; split; first exact: hVal.
  have hvol : 0 < vol (ratr q) by rewrite mulr_gt0 ?exprn_gt0 //;
    exact: (euclidean_unit_ball_volumeE R k).2.
  change ((J%:E <= (eps j * vol (ratr q))%:E)%E).
  rewrite lee_fin; apply: ltW; rewrite -(ltr_pdivrMr _ _ hvol).
  exact: hSmall _ _ hq0 (lt_trans hqi hi) hJ.
have hPae := product_almost_everywhere_from_horizontal_sections
  (euclidean_lebesgue_countably_measurable R k) (euclidean_lebesgue_countably_measurable R l)
  hPm hPsec.
have hFae := @product_almost_everywhere_second_factor R [the choiceType of Y]
  [the choiceType of Z] nu mu hn hm Fz hFz.
apply: (measure_almost_everywhere_mono hp _ (measure_almost_everywhere_and hp hPae hFae))=>
  -[y z] [hyz [hz hNz]].
have [hB _] := slice_iterated_metric_fibre_limit hz hNz.
split; first exact: hB y.
move=> e he; have [j hj] := positive_reciprocal_nat_small he.
have [i _ hi] := hyz j Logic.I.
exists (eps i); split; first exact: hEps i.
pose M r := xget 0 [set J : R | is_measure_subset_integral nu (B y r) (Dist y z) J%:E].
have hM r : 0 < r -> is_measure_subset_integral nu (B y r) (Dist y z) (M r)%:E.
  by move=> hr; exact: (xgetPex 0 (hB y r hr)).
pose g (r : real_line_metric R) : real_line_metric R := eps j * vol r.
have hG0 : continuous g.
  have hGe : g = (fun r : real_line_metric R => (eps j * euclidean_unit_ball_volume R k) * r ^+ k).
    by apply: funext=> r; rewrite /g mulrA.
  rewrite hGe; move=> r; apply: (@continuousM R R^o
    (fun _ => eps j * euclidean_unit_ball_volume R k) (fun t => t ^+ k) r).
  - exact: cst_continuous.
  - exact: real_integral_power_continuous.
have hMono r s : 0 < r -> r <= s -> ((M r)%:E <= (M s)%:E)%E.
  move=> hr hrs; exact: slice_iterated_metric_distance_integral_mono hrs
    (hM r hr) (hM s (lt_le_trans hr hrs)).
have hRat (q : rat) : 0 < (ratr q : R) -> ratr q < eps i ->
    ((M (ratr q))%:E <= (g (ratr q))%:E)%E.
  move=> hq hqi; have [a [ha hA]] := hi q (conj hq hqi).
  have hVal := @slice_iterated_metric_profile_value R k l [the metricType R of T]
    F (ratr q) y z (M (ratr q))%:E (hM (ratr q) hq).
  by rewrite (partial_function_single_valued hVal ha).
(* Federer 3.1.3(1), pp. 212–213, extends bounds from rational radii. *)
have hAll := monotone_rational_radius_bound hMono hG0 hRat.
move=> r J hr hri hJ.
have hv : 0 < vol r by rewrite mulr_gt0 ?exprn_gt0 //;
  exact: (euclidean_unit_ball_volumeE R k).2.
have hSame := EFin_inj (measure_integral_unique (hM r hr) hJ).
have hBound := hAll r hr hri.
move: hBound; rewrite hSame lee_fin /g -(ler_pdivrMr _ _ hv)=> hBound.
exact: le_lt_trans hBound hj.
Qed.

End SliceIteratedFibreDifferentiation.
