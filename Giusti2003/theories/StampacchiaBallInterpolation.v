(** Giusti (2003), section 10.4, application of Theorem 2.14.
    Apply the interpolation to the pulled-back field and return
    the restored p-th power moment to the physical ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  EuclideanBallVolume EuclideanClosedBallVolume InnerNorm RealNormUP NormMetric VectorDaniellHypotheses CompleteMetricUP
  SeparableTargetNormedMeasurability CoveringFamilyUP MetricClosedBalls LipschitzUP BorelRegularMeasureUP
  TopologicalBorel MeasureUP MeasureSplit MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  CountablyMeasurableUP CountablyMeasurableBasic
  AdmissibleDeformationRectifiableRestriction MeasureIntegralUP MeasureIntegralAlmostEquality
  SummableRealFunctionUP PartialFunctionBasic MeasurableFunctionUP MeasurableNormedFunctionUP
  RestrictedFunctionMeasurability RestrictedTotalLone TotalScalarCutoff
  RadialHolderExtensionPolar RealPower RealPowerNaturalHausdorff.
From Giusti2003 Require Import CalderonZygmundCubes JohnNirenbergCubes JohnNirenbergCellMeans JohnNirenbergMeanField
  StampacchiaCubeMeans StampacchiaHighEndpoint StampacchiaFiniteMeasureInclusion.
From Giusti2003 Require Import StampacchiaBallCampanatoPullback StampacchiaMappedField
  StampacchiaMappedCellMoment StampacchiaCubeImageGeometry StampacchiaClosedBallRestriction
  StampacchiaRestoredPowerMoment.
From Giusti2003 Require Import StampacchiaTheoremAE.
From Giusti2003 Require Import MarcinkiewiczLevelSplit.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StampacchiaBallInterpolation.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation corner := ([ffun _ : 'I_m => (-1:R)] : X).
Local Notation Root := (@giusti_calderon_zygmund_domain R m corner 2).
Local Notation S := (@giusti_jn_cube R m Root).
Local Notation mass s := (@giusti_jn_cube_mass R m Root s).
Local Notation openBall := (@metric_open_ball R E ((0:X):E) (1:R)).
Local Notation ball := (@metric_closed_ball R E ((0:X):E) (1:R)).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hmu W := (measure_restrict_is_measure hm W).
Local Notation I gamma f b := (is_measure_integral gamma (real_total_integrand f) b%:E).

Variables (F G : E -> E) (L K : R).
Hypotheses (hFG : cancel F G) (hGF : cancel G F)
  (hF : is_metric_lipschitz_bound setT F L) (hG : is_metric_lipschitz_bound setT G K)
  (hL : 0 < L) (hK : 0 < K).
Hypotheses (hMap : forall r, 0 < r -> forall x, NX (F x) < r <-> forall i, Num.norm (x i) < r)
  (hMapBack : forall x, openBall x -> Root (G x)).

Variables (V W : lmodType R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNV : is_real_norm NV) (hNW : is_real_norm NW).
Local Notation WT := (real_norm_metric_space hNW).
Hypotheses (hSep : is_separable_normed_space hNW) (hComplete : is_complete_metric_space WT).
Local Notation Meas nu f := (is_measure_measurable_function nu (partial_function_total (f : E -> WT))).
Local Notation InP u p b := (I (mu ball) (fun x => real_power (NV (u x)) p) b).
Local Notation OutP nu v p b := (I nu (fun x => real_power (NW (v x)) p) b).
Local Notation Ltwo u := (exists b, InP u 2 b).
Section AdmissibleInputs.
Variable admissible : (E -> V) -> Prop.
Hypothesis hTruncate : forall u a, admissible u ->
  admissible (giusti_marcinkiewicz_upper NV u a) /\
  admissible (giusti_marcinkiewicz_lower NV u a).
Local Notation dom u := (admissible u /\ Ltwo u).
Local Notation cut := (@giusti_jn_vector_cutoff R E W Root).
Variable T : (E -> V) -> E -> W.
Hypotheses (hLinear : forall u v, dom u -> dom v ->
    measure_almost_everywhere (mu ball) [set x : E | T (fun y => u y+v y) x = T u x+T v x])
  (hMeas : forall u, dom u -> Meas (mu ball) (T u)).
Variables (A B : R).
Hypotheses (hA : 0 <= A) (hB : 0 <= B).
Hypothesis hTwo : forall u b, admissible u -> InP u 2 b -> exists a, OutP (mu ball) (T u) 2 a /\ a <= A^+2*b.
Hypothesis hBound : forall u M, dom u -> 0 <= M -> (forall x, NV (u x) <= M) ->
  forall (b : E) r, ball b -> 0 < r -> exists c d,
    I (mu (ball `&` metric_open_ball b r)) (fun x => (NW (T u x-c))^+2) d /\
    d <= (B*M)^+2*r^+m.
Local Notation pull u := (cut (fun x => T u (F x))).

Theorem giusti_10_63_ball_interpolation_on_domain p :
  2 < p -> exists C, 0 <= C /\ forall u b, admissible u -> InP u p b ->
    exists a, OutP (mu ball) (T u) p a /\ 0 <= a <= C*b.
Proof.
move=> hp.
have hcB : measure_measurable Leb ball.
  apply: (@borel_regular_borel_measurable R E Leb hm (@euclidean_lebesgue_borel_regular R m)).
  exact: closed_borel_set (@metric_closed_ball_closed R E ((0:X):E) 1).
have hOpenB : measure_measurable Leb openBall.
  apply: (@borel_regular_borel_measurable R E Leb hm (@euclidean_lebesgue_borel_regular R m)).
  exact: open_borel_set (@metric_open_ball_open R E ((0:X):E) 1).
have heBalls := @giusti_10_63_closed_ball_restricted_measure R m ((0:X):E) 1 ltr01.
pose d := @euclidean_unit_ball_volume R m.
have hd0 : 0 < d := (@euclidean_unit_ball_volumeE R m).2.
have hd : mu ball setT = d%:E.
  by rewrite /measure_restrict setIT euclidean_closed_ball_normalized_volume // expr1n mulr1.
have hCount : measure_countably_measurable (mu ball) setT.
  apply: (@finite_measurable_set_countably_measurable R E (mu ball)).
  - exact: measure_measurable_whole (hmu ball).
  by rewrite hd ltry.
have hSide : (0:R) < 2 by rewrite ltr0n.
pose s0 := @giusti_2_14_root_cube R m corner 2 hSide.
have [hR hRM] := @giusti_jn_cube_measure R m Root s0.
change (measure_measurable Leb Root) in hR.
have hS0 := @giusti_jn_cube_mass_positive R m Root s0.
have hMap0 x (hx : Root x) : ball (F x) :=
  @giusti_10_63_map_root_into_closed_ball R m F hMap x hx.
have hPullM u (hu : dom u) : Meas Leb (pull u) :=
  @giusti_10_63_mapped_field_measurable R m F G L K hFG hGF hF hG Root ball hR hcB hMap0
    W NW hNW (T u) (@hMeas u hu).
have hData u : dom u -> Meas Leb (pull u) /\
    is_measure_summable Leb (real_total_integrand (fun x => NW (pull u x))).
  move=> hu; have [hAdm [b hb]] := hu.
  split; first exact: hPullM u hu.
  have [a [ha _]] := @hTwo u b hAdm hb.
  have [q [_ [hq _]]] := @giusti_2_14_lower_moment_bound R E (mu ball) (hmu ball)
    (fun x => NW (T u x)) d 1 2 a (ltW hd0) hd ltr01 ltac:(by rewrite ltr1n)
    (fun x => real_seminorm_nonnegative hNW.1 _) ha.
  have [e [he _]] := @giusti_10_63_mapped_field_power_moment R m F G L K hFG hGF hF hG hK
    Root ball hR hcB hMap0 W NW hNW (T u) 1 q ltr01 hq.
  exists e.
  have e0 : (fun x => real_power (NW (pull u x)) 1) = fun x => NW (pull u x).
    apply: funext=> x.
    exact (@real_power_one_exponent R (NW (pull u x)) (real_seminorm_nonnegative hNW.1 _)).
  by rewrite e0 in he.
have hAdd u v : dom u -> dom v -> measure_almost_everywhere Leb
    [set x : E | pull (fun y => u y+v y) x = pull u x+pull v x].
  move=> hu hv.
  have h := @giusti_10_63_cell_pullback_ae R m F G K hFG hGF hG Root ball hMap0
    [set x : E | T (fun y => u y+v y) x = T u x+T v x] (@hLinear u v hu hv).
  apply: (@measure_almost_everywhere_mono R E Leb hm _ _ _ h)=> x hx.
  change (Root x -> T (fun y => u y+v y) (F x) = T u (F x)+T v (F x)) in hx.
  change ((if pselect (Root x) then T (fun y => u y+v y) (F x) else 0) =
    (if pselect (Root x) then T u (F x) else 0) + (if pselect (Root x) then T v (F x) else 0)).
  case: (pselect (Root x))=> hr.
  - exact (hx hr).
  by rewrite add0r.
pose e2 := Num.sqrt (K^+m)*A.
pose AS := 1+e2.
pose F0 := K^+m*(1+L*Num.sqrt m%:R)^+m.
pose AI := 1+(2*Num.sqrt F0)*B.
have hK0 : 0 <= K^+m := exprn_ge0 _ (ltW hK).
have he2 : 0 <= e2 := mulr_ge0 (sqrtr_ge0 _) hA.
have hAS : 0 < AS by rewrite /AS; lra.
have hAi0 := mulr_ge0 (mulr_ge0 (ler0n R 2) (sqrtr_ge0 F0)) hB.
have hAI : 0 < AI by rewrite /AI; lra.
have hStrong u b : admissible u -> InP u 2 b -> exists a, OutP Leb (pull u) 2 a /\ a <= real_power AS 2*b.
  move=> hAdm hb.
  have hb0 := @total_integral_nonnegative R E (mu ball) _ _ (hmu ball)
    (fun x => real_power_nonnegative _ _) hb.
  rewrite lee_fin in hb0.
  have [a [ha hA0]] := @hTwo u b hAdm hb.
  have [q [hq /andP[_ hQ]]] := @giusti_10_63_mapped_field_power_moment R m F G L K hFG hGF hF hG hK
    Root ball hR hcB hMap0 W NW hNW (T u) 2 a (ltr0n R 2) ha.
  exists q; split; first exact hq.
  apply: le_trans (le_trans hQ (@ler_wpM2l R _ hK0 _ _ hA0)) _.
  have e0 : K^+m*(A^+2*b) = e2^+2*b by rewrite /e2 exprMn sqr_sqrtr // mulrA.
  rewrite e0 (@real_power_natural_exponent R AS 2 (ltW hAS)).
  apply: (@ler_wpM2r R _ hb0).
  by rewrite (ler_sqr he2 (ltW hAS)) /AS lerDr.
have hBMO u M : dom u -> 0 <= M -> (forall x, NV (u x) <= M) ->
    forall a : S, @giusti_jn_oscillation R m Root W NW (pull u)
      (@giusti_2_14_cube_integral R m Root W NW hNW (pull u)) a / mass a <= AI*M.
  move=> hu hM hUM a.
  have [hU hLone] := @hData u hu.
  have [D0 [hD0 hDense]] := hSep.
  have hN0 := @separable_target_measurable_normed R E W NW hNW D0 Leb hm (partial_function_total (pull u : E -> WT)) hD0 hDense hU.
  have h := @giusti_10_63_ball_campanato_pullback R m F G L K hFG hGF hF hG hK hMap W NW hNW hSep hComplete
    (T u) (B*M) (mulr_ge0 hB hM) hN0 hLone (@hBound u M hu hM hUM) a.
  apply: le_trans h _.
  have e0 : 2*Num.sqrt F0*(B*M) = ((2*Num.sqrt F0)*B)*M by ring.
  rewrite e0; apply: (@ler_wpM2r R _ hM).
  by rewrite /AI lerDr.
have hTwoOne : (1:R) < 2 by rewrite ltr1n.
pose C0 := @giusti_2_14_stampacchia_ae_constant R m 2 p hTwoOne hp *
  real_power AS (2/p)*real_power AI ((p-2)/p) +
  (real_power (mass s0) p^-1/real_power (mass s0) (2:R)^-1)*AS*real_power d ((1-2/p)*(2:R)^-1).
have hC0 : 0 <= C0.
  rewrite /C0; apply: addr_ge0.
  - apply: mulr_ge0 (mulr_ge0 _ (real_power_nonnegative _ _)) (real_power_nonnegative _ _).
    exact: ltW (@giusti_2_14_stampacchia_ae_constant_positive R m 2 p hTwoOne hp).
  apply: mulr_ge0 (mulr_ge0 _ (ltW hAS)) (real_power_nonnegative _ _).
  exact: divr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _).
exists (L^+m*real_power C0 p); split; first exact: mulr_ge0 (exprn_ge0 _ (ltW hL)) (real_power_nonnegative _ _).
move=> u b hAdm hb.
have hp0 : 0 < p := lt_trans (ltr0n R 2) hp.
have hb0 := @total_integral_nonnegative R E (mu ball) _ _ (hmu ball) (fun x => real_power_nonnegative _ _) hb.
rewrite lee_fin in hb0.
have hN := @giusti_2_14_stampacchia_ae_on_domain_full_norm R m 2 p hTwoOne hp corner 2 hSide
  E V W NV NW hNV hNW hSep hComplete (mu ball) (hmu ball) hCount d hd
  (fun u => pull u) admissible hTruncate hData hAdd AS AI hAS hAI hStrong hBMO u b hAdm hb.
have [q hQ] := @giusti_2_14_stampacchia_ae_on_domain_integrable R m 2 p hTwoOne hp corner 2 hSide
  E V W NV NW hNV hNW hSep hComplete (mu ball) (hmu ball) hCount d hd
  (fun u => pull u) admissible hTruncate hData hAdd AS AI hAS hAI hStrong hBMO u b hAdm hb.
have eQ : (fun x => real_power (NW (cut (pull u) x)) p) =
    total_scalar_cutoff Root (fun x => real_power (NW (pull u x)) p).
  apply: funext=> x.
  change (real_power (NW (if pselect (Root x) then pull u x else 0)) p =
    total_scalar_cutoff Root (fun y => real_power (NW (pull u y)) p) x).
  case: (pselect (Root x))=> hx.
  - by rewrite total_scalar_cutoff_on.
  by rewrite total_scalar_cutoff_off // (real_seminorm_zero hNW.1) real_power_zero_base ?gt_eqF.
rewrite eQ in hQ.
have hQR := (@restricted_real_integral_cutoff_iff R E Leb hm Root _ q%:E hR).2 hQ.
have hu2 : dom u.
  have [b0 [_ [hb0' _]]] := @giusti_2_14_lower_moment_bound R E (mu ball) (hmu ball)
    (fun x => NV (u x)) d 2 p b (ltW hd0) hd (ltr0n R 2) hp
    (fun x => real_seminorm_nonnegative hNV.1 _) hb.
  by split=> //; exists b0.
have hQM := @measurable_function_for_restricted_measure R E WT Leb hm Root _ (hPullM u hu2).
have hQ0 := @giusti_10_63_power_bound_from_norm R E W NW hNW (mu Root) (hmu Root) hSep
  (pull u) p q b C0 (ltW (lt_trans hTwoOne hp)) hb0 hC0 hQM hQR hN.
have [a [ha /andP[ha0 hAX]]] := @giusti_10_63_bilipschitz_cell_moment R m G F K L hGF hFG hG hF hL
  openBall Root (fun x => real_power (NW (pull u x)) p) q hR hMapBack (fun x => real_power_nonnegative _ _) hQR.
exists a; split.
- rewrite heBalls.
  apply: (@measure_integral_almost_equal R E (mu openBall) (hmu openBall) _ _ _ ha).
  apply: (@measure_almost_everywhere_mono R E (mu openBall) (hmu openBall) _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hm openBall))=> x hx.
  exists ((real_power (NW (T u x)) p)%:E).
  rewrite !real_total_integrand_graph /giusti_jn_vector_cutoff.
  by case: (pselect (Root (G x)))=> hR0; [rewrite hGF | case: hR0; exact: @hMapBack x hx].
apply/andP; split; first exact ha0.
by rewrite -mulrA; exact: le_trans hAX (@ler_wpM2l R _ (exprn_ge0 _ (ltW hL)) _ _ hQ0).
Qed.
End AdmissibleInputs.

Variable T : (E -> V) -> E -> W.
Hypotheses (hLinear : forall u v, Ltwo u -> Ltwo v ->
    measure_almost_everywhere (mu ball) [set x : E | T (fun y => u y+v y) x = T u x+T v x])
  (hMeas : forall u, Ltwo u -> Meas (mu ball) (T u)).
Variables (A B : R).
Hypotheses (hA : 0 <= A) (hB : 0 <= B).
Hypothesis hTwo : forall u b, InP u 2 b -> exists a, OutP (mu ball) (T u) 2 a /\ a <= A^+2*b.
Hypothesis hBound : forall u M, Ltwo u -> 0 <= M -> (forall x, NV (u x) <= M) ->
  forall (b : E) r, ball b -> 0 < r -> exists c d,
    I (mu (ball `&` metric_open_ball b r)) (fun x => (NW (T u x-c))^+2) d /\
    d <= (B*M)^+2*r^+m.

Theorem giusti_10_63_ball_interpolation p :
  2 < p -> exists C, 0 <= C /\ forall u b, InP u p b ->
    exists a, OutP (mu ball) (T u) p a /\ 0 <= a <= C*b.
Proof.
move=> hp.
have [C [hC h]] := @giusti_10_63_ball_interpolation_on_domain
  (fun _ => True) (fun _ _ _ => conj Logic.I Logic.I) T
  (fun u v hu hv => @hLinear u v hu.2 hv.2) (fun u hu => @hMeas u hu.2)
  A B hA hB (fun u b _ => @hTwo u b) (fun u M hu => @hBound u M hu.2) p hp.
exists C; split=> // u b hb.
exact: (@h u b Logic.I hb).
Qed.
End StampacchiaBallInterpolation.
